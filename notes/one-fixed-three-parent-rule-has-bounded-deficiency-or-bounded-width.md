# One fixed strict three-parent replacement cannot reproduce the programmable grammar

Fix **one signed template**, matched up to signed variable renaming and row order, or proper identifications as detailed below. It selects $r\le3$ individually irredundant proper ternary parents, emits $r+1$ proper children with one globally fresh name, preserves all terminal names within the selected patch, and has the same existential projection with every child indispensable. From any fixed finite seed, one of the following holds for every history using this template alone:

* maximum matching deficiency is bounded by its seed value, or
* primal treewidth has a bound depending only on the seed.

The first case admits fixed-deficiency polynomial SAT decision; the second admits deterministic linear encoded-time SAT decision by fixed-width recognition and dynamic programming. These assertions allow arbitrary final changes in signs. They also hold when at most one inherited literal is changed at the birth of a genuinely new child at each step and all subsequent matches use the actual signs. This is a classification of **one strict template of arity at most three**. The finite menu of three-parent templates can together program arbitrary 3-SAT with linear encoded cost. [Szeider](https://www.ac.tuwien.ac.at/files/pub/szeider-jcss-2004.pdf) · [Bodlaender](https://doi.org/10.1137/S0097539793251219) · [Strict three-parent programming](three-parents-without-dropping-any-terminal.md)

For $r\le2$ the matching alternative was [verified separately](the-smallest-projectively-essential-matching-loss.md). For $r=3$ with every child containing the fresh name, the [two losing classes](one-three-parent-all-pivot-rule-and-the-dormant-tail-bound.md) each have bounded width, while every other class preserves the matching bound. It remains to cover three parents with a terminal-only child.

## The finite classification

The pivot occurs in both signs and hence in at least two children. A possible matching loss means that some terminal set $I$ matching independently into old rows cannot, together with the fresh name, be matched independently into the four children. Without this possibility, freeze an optimum outside matching to get no increase in deficiency.

Exactly seven unsigned layouts survive this local test together with the Boolean projection and single deletion tests. Every source consists of a complementary pin $P(b,c;a)=(b,c,\pm a)$ and a carrier on $a,d,e$, with five different names. In the following table concatenate names for an unsigned triple, $z$ is fresh, and an exponent denotes multiplicity. Rows within triples and triples within a list are unordered.

| Pattern | Children | Normalized descriptions |
|---|---|---:|
| 1 | $ade, bcd, bcz, bdz$ | 96 |
| 2 | $ade, bcd, bdz, cdz$ | 48 |
| 3 | $ade, bcz, (bdz)^2$ | 24 |
| 4 | $ade, bcz, bdz, cdz$ | 24 |
| 5 | $adz, aez, (bcd)^2$ | 24 |
| 6 | $adz, dez, (bcd)^2$ | 24 |
| 7 | $adz, dez, (bce)^2$ | 24 |

For pattern 3 the retained carrier has exactly its old signs and the two output rows on $bdz$ differ exactly in the sign on $d$, so their binary pin has heads $b,z$. This signed detail enters the proof. For the other six patterns the scope argument suffices.

The [exhaustive program](../audits/three_parent_retained_loss_shapes.py) normalizes the first two parent rows up to signed renaming and enumerates the third row by its subset of old names, their signs, and first occurrences of new names. It discards parents without private failures. Enumerate one or two implied terminal-only triples. The remaining pivot rows use both signs, one sign occurring once. For each residual binary edge of the singleton color, enumerate the remaining one or two residual binary edges of the other color. With falsity masks, take the union of the terminal-only rejection masks and the intersection of the rejection sets of the two pivot colors. Enforce exact projection, all single-row tests, and equality of terminal sets. Exhaust all old independent terminal sets of size at most three. The 264 descriptions with a failed augmentation have precisely the table's seven layouts; the program checks the distinguished signs of the paired rows and the unchanged signed carrier in pattern 3 directly. These are counts before the final signed-isomorphism quotient, not counts of distinct signed templates.

## Width under each layout

Write $K=\sum_T\lfloor m_0(T)/2\rfloor$ for the number of disjoint pairs on identical unsigned triples in the seed. Represent each two occurrences on a current triple by a token, with at most one singleton left per triple.

**Patterns 1 and 2.** Consuming the doubled source spends one token; $ade$ is retained. The two fresh scopes are distinct. Adding the one old triple $bcd$ restores a token only if its previous multiplicity was odd. Thus there are at most $K$ occasions when $bcd$ was entirely absent. Place the names of all such triples in every decomposition bag, paying at most $3K$. Every other emitted old triple was already a clique at its introduction. The neighbors of the new $z$ are contained in $b,c,d$. Join a bag for $z$ and this clique to a bag covering it; one may keep all earlier edges in the supergraph. This gives a constant width bound.

**Pattern 4.** Only the carrier is retained and all three newly born scopes are distinct. Every application spends a token without replacement. There are at most $K$ applications.

**Patterns 5, 6 and 7.** In unsigned scope terms these move one token to a new triple and split the carrier $ade$ in the ordinary one-parent manner. The two split children have different scopes and contain the fresh name. The new doubled triple differs from both old scopes; it can coincide with other existing occurrences without changing their old token/singleton allocation. Select a token on the source triple. For the carrier consume its singleton if it has one. Otherwise one carrier token must be broken: retain one of its rows as a singleton and split the other. The number of tokens decreases once for each such breakage and is otherwise preserved, so there are at most $K$ breakages. One can make these choices without regard to signs because the unsigned updates depend only on the chosen scopes.

After discarding the current token rows, the entire background therefore consists of ordinary-split descendants of initial singleton rows, together with roots on at most $K$ more triples from carrier-token breakages. A breakage contributes two root copies on the same three names, one immediately split. Each final token contributes just one further triple of names. Include the names of these at most $2K$ arbitrary triples and all seed names in every bag. Ordinary splits below these roots attach through their parent triangles with one fresh name; all names of a later arbitrary root were already included globally. This constructs a bounded-width supergraph of the final instance.

**Pattern 3.** The carrier $ade$ is retained. Each new doubled scope is fresh at birth and has exactly the two rows on $bdz$; no later step adds an old row outside the retained carrier. Consequently any selectable pair on this nonseed scope has the distinguished dummy $d$. A single optional sign edit on one member at birth either makes the two signed rows identical or makes them differ in two coordinates, in which case they can never be selected together as the required complementary pair. It cannot exchange the distinguished coordinate for another one. The initial pairs may be ambiguous; keep all seed names in every bag.

Track each remaining nonseed token by a virtual binary edge on its two heads. Using a token with heads $b,c$ pastes the new row $bcz$ and its successor virtual edge $bz$ onto that edge. Reading or retaining the carrier does not create background edges. Initial choices use seed names, regardless of their distinguished positions. Thus the whole background plus virtual edges has bounded treewidth by attaching a triangle on $b,c,z$ each time. To restore the final physical tokens, at most $K$ in number, include their individual selectors in every bag. The head edge of each token is already covered. Any token born with an unusable sign edit is simply a terminal token for this construction, with its intended virtual head edge still available.

These arguments distinguish the combinatorial limit of one rule from the ability to encode a hard language by combining rules. They do not yield an unrestricted lower bound.


## Reusing or identifying names

A formerly fresh variable can freely reappear as a terminal in any later step. The distinguished new name in each step must still be globally fresh. Even identification of different old template names, possibly after complementing one, is harmless if all rows remain proper and the signed move remains admissible.

For a zero-loss template, let distinct quotient names $I$ match into selected parents. For each matched incidence choose the corresponding old formal name at that position. These representatives are distinct and independently matchable in the generic template. Its augmentation by the pivot descends to an augmentation of $I$ because their quotient images are still distinct. In the all-pivot clique case the image of a clique remains a clique. In the doubled-source all-pivot case the extra feed may coincide with the old doubled scope ($y=q$). Spending three rows of one multiplicity spends at least one token, and an inactive returning tail cannot equal an active endpoint.

For retained patterns 1 and 2 properness keeps $a,b,c,d$ distinct, so the carrier, doubled source and added old triple remain three different scopes. Pattern 4 still has three distinct fresh scopes. In patterns 5–7 the arriving selector of the new packet cannot equal its heads or the old selector $a$; thus the carrier, outgoing packet and incoming packet are distinct and the two ordinary split rows remain different. In pattern 3 the essential additional possibility is $d=c$. The three newborn rows then coalesce on $b,c,z$. Include this whole triangle when the packet is born; it already attaches along the old head edge $b,c$. Any later pair of its rows, in any distinguished orientation including after one birth edit, has both heads in that triangle. In noncoalesced births only the original two rows occur, as in the preceding proof. These cases exhaust the scope identifications preserving properness; the finite program also checks the required structural incidences after every set partition of the five terminal names.
