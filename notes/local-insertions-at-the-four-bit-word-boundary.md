# Endpoint-local insertions at the four-bit word boundary

Take all 256 cyclic masks of length eight. Insert a bit immediately after position $g$, numbering positions from zero at the least significant bit. The packed nine-bit input has two four-bit words and a one-bit tail. The cover verdict means that every cyclically adjacent pair contains a one. Flipping the two terminal labels gives the SAT verdict on this catalog. The eight-bit source has exact worst-case clock eight at its canonical three-bit width. [Source clock](eight-instructions-for-the-complete-eight-bit-cycle.md)

For a rule that depends only on the two endpoints, XOR and OR exhaust the universally verdict-preserving possibilities at each gap. The input with all exterior bits equal to one forces $f(0,0)=0$, $f(0,1)=1$ and $f(1,0)=1$. Both values of $f(1,1)$ work. Each resulting rule preserves the verdict because it preserves whether the subdivided edge is uncovered, for every choice of the exterior.

| Gap after position | XOR image, clock at most | OR image, clock at most |
| --- | ---: | ---: |
| 0 | 8 | 8 |
| 1 | 8 | 8 |
| 2 | 8 | 8 |
| 3 | 8 | 8 |
| 4 | 8 | 8 |
| 5 | 8 | 8 |
| 6 | 8 | 8 |
| 7 | **7** | **7** |

Each numerical entry is an executable witness. Programs can specialize to the gap and to the rule. All sixteen endpoint-local transformations admit an eight-instruction program on their respective eight-to-nine images. This rules out every choice of the fixed gap and endpoint function as a way to force a ninth instruction. The table includes the earlier gap-zero XOR program as a reference case. [Native trees, verdicts and clocks on all images](../lean/NineBitLocalInsertionClocks.lean) · [Earlier XOR transfer](the-xor-insertion-raises-the-seven-bit-native-clock-and-stops-at-nine.md)

At gap seven the inserted bit is the entire tail. The two leading nibbles still contain the unchanged source. One decision tree reads just those nibbles, then uses up to five comparisons and arithmetic operations combined. On all 512 completions its total cost is five on 12 files, six on 260, and seven on 240. Its output equals the source verdict even if the new bit was chosen using all eight old bits. Thus the seven-instruction bound holds simultaneously for every context-dependent verdict-preserving insertion at this last gap.

At gap five, the XOR program begins with the two full-word loads and compares them. It reads the tail only on branches that need it. Eighteen masks finish after reading just the first two words. The other 238 read the tail. Across all 256 masks, eleven take seven instructions and 245 take eight. Charging the tail load at the start on all paths would overcharge some executions.

The Lean file evaluates native unsigned and signed comparisons, four-bit arithmetic, loads, and branch costs. Each branch charges one instruction for the comparison plus one for any arithmetic operand. Every terminal carries its verdict at zero further cost as in the source clock. The theorem quantifies over the 16 binary Boolean truth tables at each of the eight gaps, checks that every tail read is preceded by a load, and verifies both the verdict and clock on all images of every preserving rule. The cases measure only this packed selector representation. An inference about unrestricted SAT would require a lower bound at arbitrarily large ordinary formula lengths.
