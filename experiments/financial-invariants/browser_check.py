"""Optional UI regression: pip install playwright; playwright install chromium."""
import argparse, json
from pathlib import Path
from playwright.sync_api import sync_playwright

parser = argparse.ArgumentParser()
parser.add_argument("--chromium")
parser.add_argument("--frames",type=Path)
args = parser.parse_args()
root = Path(__file__).resolve().parent
results = json.loads((root/"results.json").read_text())["results"]
with sync_playwright() as p:
    b=p.chromium.launch(executable_path=args.chromium,args=["--no-sandbox","--disable-dev-shm-usage","--single-process","--no-zygote"])
    page=b.new_page(viewport={"width":970,"height":810})
    errors=[]
    page.on("pageerror", lambda e: errors.append(str(e)))
    page.goto((root/"index.html").as_uri())
    def check(mode,key):
        page.select_option("#mode",mode)
        page.select_option("#prop",key)
        page.click("button")
        return page.evaluate("([m,k])=>scan(m,k)",[mode,key])
    for mode, properties in results.items():
        for key, expected in properties.items():
            result=check(mode,key)
            assert result["first"] == (None if expected=="unsat" else expected)
            assert bool(result["count"]) == (expected!="unsat")
            assert ("Counterexample" in page.locator("#headline").inner_text()) == bool(result["count"])
    if args.frames:
        args.frames.mkdir(exist_ok=True, parents=True)
        for i,key in enumerate(["conservation","settlement"]):
            check("early_division",key)
            page.screenshot(path=str(args.frames/f"{i}.png"))
    page.set_viewport_size({"width":375,"height":810})
    check("narrow_product","settlement")
    assert page.evaluate("document.documentElement.scrollWidth <= innerWidth")
    assert not errors, errors
    print(f"Chromium {b.version}: 15/15 UI results and least witnesses match Z3. Mobile width 375px passes. No page errors.")
