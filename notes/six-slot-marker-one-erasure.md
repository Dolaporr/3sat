# Marker one erases the one-word difference

This follow-up uses the opposite-verdict DIMACS pair and the `alssPX` LOAD-entry schedule from [PR #4](https://github.com/aeyakovenko/3sat/pull/4). Fix a positive subtract step `k` and a native word modulus `Q` with `16*k+32 ≤ Q`. Write `H` for the common header word, with `Q/8 ≤ H < Q/4`. The cursor stamps its own address, the raw STORE writes the marker at the loaded word's value, and the ALU sets `p = (x-k) mod Q`.

With raw STORE marker one, the first six addressed replies are

| LOAD | Address | Reply |
| ---: | --- | --- |
| 1 | `0` | `H` |
| 2 | `H-k` | `0` |
| 3 | `Q-k` | `0` |
| 4 | `Q-k` | `Q-k` |
| 5 | `Q-2k` | `0` |
| 6 | `Q-k` | `1` |

The aliased raw STORE after load 4 writes one into `Q-k`. This is where the marker-zero carry invariant stops applying. Load 6 gets that one, then its raw STORE writes one to address 1 in both executions. That address holds the entire initial difference. After this store and the shared ALU update, both states are identical.

Lean checks equality of addressed replies at every horizon on the concrete padded DIMACS pair and rules out opposite first verdicts for a deterministic controller over the common input length and LOAD history. The latter statement also covers the other raw-STORE-last order `aslsLSAS` by equality of complete continuing turns. The theorem works at LOAD boundaries and uses the stated header and step assumptions. It leaves the marker-one timed-branch refinement and any ledger changes open.

Run from this branch with Lean 4.19.0 and Python 3.

```sh
python3 tools/check_six_slot_native_carry.py --marker-one
python3 tools/replay_six_slot_marker.py
```

The Python audit evaluates 36 paired runs at widths 256, 272 and 288, using 2,048 LOADs per input. Open `replays/one-word.html` in a browser to compare the first 12 loads at `k = 1`. The two initial word values and all 48 displayed address–reply pairs were cross-checked against evaluation of PR #4's original Lean witness and `reads` function.
