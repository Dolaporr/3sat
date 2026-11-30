# Batch 9 review draft

**Proposed title**

Certify the zero-marker carry horizon and classify the width-288 erasure exceptions

## Reviewer summary

This follows Batch 8 at `9b511b4`. It adds an exact modular audit of
the six-LOAD failures, a Lean-verified delay for the zero-marker negative
step, and longer complete-state traces. The upstream model and classifier
at `3e35bf8d62fa9ad90273e607c308b8b94fb231c9` are byte-identical to those
at `d380074`. The working count is 104 open keys.

### Large steps at width 288

For each marker 1–15, the runner partitions every canonical magnitude
k in 1,…,Q−1, where Q=2²⁸⁸. It intersects the exact LOAD-6 failures
with a ten-LOAD affine interval sweep, then counts each outcome by
k modulo eight. Even marker/even step cases are classified under
the existing Lean divisibility theorem, including when the layout
happens to produce an earlier read.

For all other cases on the first padded layout, the marker word is
either erased or read by LOAD 10. Changing the header spacing changes
the word H at address zero and eliminates the layout-dependent
exceptions near H. Exactly 16 (m,k) cases read the edit first in both
layouts:

| Marker class | Residual step magnitudes |
|---|---|
| Odd m | Q−m |
| m ≡ 2 (mod 4) | Q−m/2 and Q/2−m/2 |
| m ≡ 0 (mod 4) | None |

These are finite-width observations for the two specified DIMACS
layouts. In alternate-edit controls, 14 of the 16 residual cases
visited all eight residues without distinguishing the pair in 2,048
LOADs. The other two distinguished the chosen alternative at LOAD
3 or 6. Residue-class membership alone does not supply a general
lockout for these residuals. A fixed integer negative displacement
does satisfy the separate Batch 8 positive-marker theorem at
sufficiently large standard widths; the displayed exceptional
magnitudes grow with Q.

### Marker zero and odd steps

The padded SAT and UNSAT pair now differs at address one, so the first
LOAD sees the same header word for **every** k. The symbolic sweep of
all odd magnitudes gives three cases where the edit is read by LOAD
12. The other odd magnitudes match through LOAD 12 on this pair.
One early counterexample is k=H−1, which loads the edited word at
LOAD 2 despite matching LOAD 1.

There is a stronger result for each **fixed positive integer k** at
sufficiently large native width, with marker zero, raw-last STORE
order and LOAD entry. Put bᵢ=Q−(i+1)k and choose
n=⌊Q/(2k)⌋. The first two LOADs are at zero and H−k. The latter is
exterior and initially zero. The cursor then reaches b₀, and
b₀,…,bₙ₋₁ are distinct exterior addresses with initial value zero.
The header trip writes only at 0, H and H−k, below this segment.

A zero reply stamps its own address and resets to b₀. A self reply
clears its own address because the raw STORE wins, then advances to
bᵢ₊₁. The two actions implement a binary carry. Overflow through n
initially clear addresses takes 2^(n+1)−2 turns, after which the next
cut is at bₙ. Lean verifies the initialization, refinement against
runDual, and the exact overflow count. For the other raw-last
LOAD-first order, the same recurrence follows from batch 7's
rawLastEqual theorem. Instantiating the exterior inequalities on
the native DIMACS pair gives identical replies before LOAD
2^(n+1)+1. An earlier exit sees the same registers and must give a
common verdict. This is a time obstruction for the fixed-step
family, and the trace beyond that bound is still open. Eighteen
native runs checked the first twelve carry levels.

### Four native continuations

All four Batch 8 survivor pairs matched through LOAD 16,384, with
their first 8,192 serialized states reproducing the previous
SHA-256 digests. There was no exact cycle and no distinguishing
LOAD within the bound. Every cursor had both upward and downward
steps, so none of the four observed full-word traces is monotone.
No conclusion about later divergence follows from these bounded runs.

## Reproduce

```sh
python3 audits/alss_asls_engine/run_batch9.py "$UPSTREAM" --lean "$LEAN" --output /tmp/alss-batch9
BATCH9_TRACE_DIR=/tmp/alss-batch9 python3 -m unittest discover -v -s audits/alss_asls_engine
```

Lean 4.19.0 compiled with zero sorry declarations and zero custom
axioms. The evidence retains Batch 7's bounded UNSAT and UNKNOWN
results separately. PR #3 was not updated by this batch.

[Lean refinement](../audits/alss_asls_engine/ZeroMarkerCarry.lean) ·
[Residue ledger](../audits/alss_asls_engine/batch9-results/large-step-mod8.tsv) ·
[Evidence](../audits/alss_asls_engine/batch9-results/evidence.json)
