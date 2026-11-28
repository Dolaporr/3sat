"""Read finalized loader metadata and hash full ProgramData payload (including padding)."""
import base64, hashlib, json, sys, urllib.request
from pathlib import Path

alphabet = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
def base58(buf):
    n = int.from_bytes(buf, "big")
    out = ""
    while n:
        n, i = divmod(n, 58)
        out = alphabet[i] + out
    return "1" * (len(buf)-len(buf.lstrip(b"\0"))) + out

def account(address):
    body = {"jsonrpc":"2.0","id":1,"method":"getAccountInfo","params":[address,{"encoding":"base64","commitment":"finalized"}]}
    req = urllib.request.Request("https://api.mainnet-beta.solana.com", data=json.dumps(body).encode(),headers={"Content-Type":"application/json"})
    with urllib.request.urlopen(req,timeout=20) as response:
        r = json.load(response)["result"]
    a = r["value"]
    assert a["owner"] == "BPFLoaderUpgradeab1e11111111111111111111111"
    return base64.b64decode(a["data"][0]), r["context"]["slot"], a["executable"]

if __name__ == "__main__":
    manifest = json.loads(Path(sys.argv[1]).read_text())
    records = {}
    for role in ("percolator","matcher","rewardModule","oracleAdapter"):
        data, slot, executable = account(manifest[role])
        assert executable and len(data)==36 and data[:4]==bytes([2,0,0,0])
        pd = base58(data[4:])
        blob, read_slot, _ = account(pd)
        assert blob[:4]==bytes([3,0,0,0]) and blob[45:49]==b"\x7fELF"
        records[role] = dict(program=manifest[role],programData=pd,programReadSlot=slot,dataReadSlot=read_slot,
                             deploymentSlot=int.from_bytes(blob[4:12],"little"),allocatedPayloadBytes=len(blob)-45,
                             allocatedPayloadSha256=hashlib.sha256(blob[45:]).hexdigest())
    print(json.dumps(records,indent=2))
