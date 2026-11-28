# Draft issue · Add funding configuration golden vectors to CreateMarket tests

The current client guard suite checks a raw funding word at instruction offset 28. A regression test can also exercise the named-field packer and check its exact eight wire bytes in both the base and reward-bearing layouts.

The attached patch adds one offline unit test. The round-4 manifest gives the first fixture. Its base and cap both equal 100, so a swap of those lanes would survive that fixture alone. The second fixture uses four distinct values, crosses byte boundaries and sets the high bit of the last lane. It expects the bytes 01 01 ff 01 05 00 01 80. The test uses the public client builders. It adds no package dependencies and changes no runtime code.

Applied to CLI 08e3422, the local unit suite passed 71/71. Would this pair of fixtures be useful in tests/lean/client-guards.test.ts?

## Apply and run

From this experiment directory, using the fresh CLI clone described in README.md:

```sh
patch_path="$(pwd)/upstream.patch"
cd /tmp/percolator-cli-lab
git switch --detach 08e3422f3997997aa226cfdd92c923bdacc3b39f
git apply --check "$patch_path"
git apply "$patch_path"
npm install --ignore-scripts --no-audit --no-fund
node --import tsx --test tests/lean/*.test.ts
```

The captured [test log](upstream-tests.log) uses Node 24.22.3 with npm-resolved dependencies. The repository also supplies a pnpm lockfile. The issue and tweet are drafts.

## Tweet

@aeyakovenko Round 4’s funding config has base = cap = 100. A swap would pass that fixture. I added a distinct-lane test through CreateMarket. Both layouts pass. Also built a tiny SAT lab showing when conservation misses a wrong payment.
https://github.com/Dolaporr/3sat/tree/research/financial-invariants/experiments/financial-invariants

## Ten-second demo

Open demo.gif, or open index.html and choose “Divide too early.” Check Conservation, then Exact settlement. Both runs cover the same 65,536 inputs. The second run shows the receiver missing one unit.
