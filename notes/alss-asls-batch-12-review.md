# Batch 12 — cursor-last self-stamping in ALSS

The Batch 11 native DIMACS pair first differs at a quadratic number of
LOADs for cursor-last `alssXP` with fixed step magnitude `k = 1`.
For every fixed `k > 0` the pair has a proved quadratic lower bound.
The upper bound here covers the exact pair and `k = 1`.

## Pins and scope

- Proof base `315ffb310199058ce7d4cb195715025518d3bbcb`, the submitted head of
  [upstream PR #4](https://github.com/aeyakovenko/3sat/pull/4).
- Upstream `main` reconciled at `33e94a056031fc22967346cd5bc6ea477d7ba07d`.
  The two imported upstream Lean files and the relevant classification notes
  are byte-identical between the proof base and this upstream pin. Upstream's
  arithmetic note still shows 126 open of its 192 canonical arithmetic tuples.
  The research working ledger uses prior batch exclusions and remains at 104.
- Exact keys `(alssXP,p,c,x,c,sub)` and `(alssXP,p,c,c,x,rsub)`.
  The zero marker is the raw STORE payload. The ALU immediate selects the
  independent negative step magnitude `k`. Entry is at LOAD with both registers
  zero and native width `D=1`. LOAD horizons refer to continuing turns in
  upstream `runDual`.

## Kernel-checked results

At a LOAD cut with cursor `p`, the machine reads `x = M[p]`, performs
`M[x] ← 0` followed by `M[p] ← p`, then sets `p ← (x-k) mod Q`,
where `Q = 2^w`. The lemma `turn_eq` identifies this with upstream
`stepDual .alssXP`. For `x = p` both stores hit the same address and
the second restores the pre-turn value. `self_stamp` proves that the
whole memory is unchanged in this case.

| Theorem | Conclusion |
| --- | --- |
| `passes` | At the start of exterior pass $t$, addresses $a_0,\ldots,a_{t-1}$ are stamped, where $a_i=Q-(i+1)k$. LOADs at those addresses advance one cell each. The zero reply at $a_t$ stamps that address and resets the cursor to $a_0$. The pass takes $t+1$ LOADs. |
| `alssXP_delay_bound` | When $16k+32\le Q$, the native pair's addressed replies agree through $2+n(n+1)/2$ LOADs inclusive, with $n=\lfloor Q/(2k)\rfloor$. The first two LOADs are the common header and the blank at $H-k$. |
| `delay_in_input_bits` | The exterior LOAD count is at least $m(m+1)/2$, where $m=\lfloor N/(2k)\rfloor$ and $N$ is the encoded bit length. |
| `unit_step_distinguishes` | For $k=1$, both executions reach address 1 with the original word intact. Their addressed replies agree up to that LOAD and differ on it. The LOAD index is at most $2Q(Q+1)+Q+1$, with $Q=65{,}536N$ for this family. |
| `header_dependent_two_loads` | If the step may be chosen separately for each length as $k=H-1$, the exact path is $(0,H),(1,M[1])$. The peers have different second replies. |

The upper bound uses a decreasing natural-number rank. Each cell gets score
2 for a nonzero self-stamp, 1 for zero, and 0 otherwise. A raw clear loses at
most one point. At a nonzero cursor a nonself reply strictly increases
total memory score. A zero-cursor nonself reply can tie on score and still
decreases the cursor rank. Self-replies advance the cursor backward at
unit step, with zero placed above $Q-1$ in the cursor rank. The combined
rank strictly decreases prior to reaching address 1. No original packed
word equals 1, and the proof tracks that property before the first hit,
so a raw clear or cursor stamp cannot erase the distinguishing word.

The native pair's validity and opposite satisfiability come from
`NativeDIMACS.paddedSemantics` and `oppositePadded` on the pinned base.
The result at `k=1` determines how fast these two inputs are distinguished.
General SAT correctness, a uniform bound on the first distinguishing read
for `k>1`, and the other ASLS entry remain open in this batch. No
unrestricted correctness entry was removed. The schedule matrix enumerates
six canonical keys as eight rows because each canonical ASLS key has two
execution representatives.

## Reproduce

From this checkout, with Lean 4.19.0 and Python 3:

```sh
python3 tools/check_alss_xp.py --evidence /tmp/alss-xp.json
# If needed, pass --lake /path/to/lean-4.19.0/bin/lake
```

The checker builds in a fresh Lake package and audits the reported axioms.
The independent Python interpreter matches 12 finite native-width
prefixes through 4,096 LOADs each, evaluates the three concrete two-LOAD
traces, and tests finite small-word cases. The interpreter does not run
the native unit-step trajectory to the quadratic horizon. See the
[machine-readable evidence](../audits/batch12/evidence.json) and
[build and replay log](../audits/batch12/verification.log).
