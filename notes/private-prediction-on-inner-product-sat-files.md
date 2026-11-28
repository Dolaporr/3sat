# A SAT solver must send bits the receiving side cannot predict

Give two parties disjoint physical parts of the input and all work memory. Each knows its entire side from the start, and the party holding the next memory address simulates the deterministic solver. At an ownership switch the sender supplies the live controller. Before each incoming bit the receiver may use its **entire private input, all public bits sent so far, and unlimited local computation** to predict it. Each prediction is tested against the genuine transmitted bit. The two parties can use different predictors.

There are explicit ordinary proper DIMACS files, on both verdicts, where a solver taking $O(N)$ steps on the family must incur $\Omega(N/\log\log N)$ such mistakes. An $O(N^2)$ clock gives $\Omega(N/\log N)$ by the same proof, and an $O(N/\log N)$ clock gives $\Omega(N)$. Here $N$ counts all encoded bits. The result holds with exponentially high probability over independent private data. It holds on one file and all its single-payload-bit neighbors simultaneously, even for a choice among $2^{\epsilon N}$ public triples of partition and predictors for sufficiently small $\epsilon>0$. The family can contain an arbitrary SAT core. Each requested polynomial clock is an assumption about the solver's time on the displayed family for the parameters at issue.

## One word boundary inside a decimal variable name

Take $r=2^t$ blocks, even $k=2\lfloor t/128\rfloor$, and $m=rk$. Alice and Bob hold independent $x,y\in\{0,1\}^m$. Split each into $r$ consecutive $k$-bit words. On every adjacent coordinate pair use the binary matrix $J(u,v)=(v,u+v)$. Each of $I,J,I+J$ is invertible. For public offset bits $c_0,c_1$ and an arbitrary proper 3-CNF $G$ of encoded length at most $rt$, let $s=\operatorname{SAT}(G)$ and set

$$
 D_0=c_0+\langle x,y\rangle_{\mathbb F_2},\quad
 D_1=c_1+\langle x,Jy\rangle_{\mathbb F_2},\quad
 f_s(x,y)=\operatorname{Maj}(D_0,D_1,s).
$$

On $D_0\ne D_1$ the verdict equals the core decision. This occurs on half the files up to an exponentially small discrepancy, as shown below. To embed an arbitrary core without solving it, use $x=y=0$ for unequal offsets and $x=y$ equal to the first unit vector for equal offsets. Choose the first sufficiently large scale with $rt\ge|G|$ for a linear-length reduction.

For each possible local pair $(u,v)$, reserve the two canonical **decimal** variable identifiers obtained by concatenating a digit 7 or 8 with the $k$ bits of $u$ and the $k$ bits of $v$ as ASCII digits. Public clauses pin these variables to $\langle u,v\rangle$ and $\langle u,Jv\rangle$. Every private reference to one of these variables uses the actual data pair in one block. Two XOR chains accumulate the parities starting with their public offsets. An XOR gate takes four proper ternary clauses. Introduce a bit $e$ that enables $G$ and require the three binary clauses for majority one on $(D_0,D_1,e)$. Every shorter clause can be padded with a public false literal or expanded using fresh dummy literals of both signs. The gated dual-rail core gives an always satisfiable disabled branch and the exact original decision when enabled. Majority is increasing in $e$, so the SAT verdict is the desired majority with $s$. Reserve tables, flags, gates, and rails in disjoint name spaces by prefixing public digits. Numeric renaming in increasing order of the original variable numbers never lengthens their canonical spellings before a fixed prefix is added. [Linear-size gated proper 3-SAT core](pivotal-address-generation-around-an-np-complete-core.md)

Choose a budget $N=2^Krt$ bits for a sufficiently large fixed $K$ before laying out the formula. Use the ordinary byte-aligned width $w=16\lceil\log_2(N+2)/16\rceil$ and $W=w/8$ bytes per physical word; other fixed byte-aligned logarithmic widths can use a smaller fixed coefficient in $k$. For large $t$, $k+2\le W$. Before **each data-dependent occurrence** of a mixed identifier, place at least $2W$ separator spaces, then at most $W-1$ additional spaces so the first byte of $v$ starts at a physical word boundary. Include any minus sign when computing the alignment. The preceding word contains the namespace and $u$; the following word contains $v$. No word can contain data from both parties. The same two target word addresses are used for every setting at that occurrence. The public pin table has $O(2^{2k})$ records with names of $O(k)$ digits. The chains have $O(r)$ records of $O(\log r+W)$ bytes each, and the gated core uses $O(|G|)$ bits. Public pin clauses for every reserved name keep the maximum independent of the private inputs. All budgets fit for a large fixed $K$. Fill to $N$ with spaces. This gives $N=\Theta(m)$ even counting the header, the entire pin table and every alignment byte. A data bit occurs only a bounded number of times, always in one digit per occurrence.

For a fixed public core, one globally correct solver recognizes this template in $O(N)$ RAM steps. It can infer the parameter from the public length, regenerate the known clauses and alignment, and compare the private fields with repeated copies stored by block. Generating the public pair table and all its pinned values costs $O(2^{2k}\operatorname{poly}(t))=o(N)$. The gates have a fixed repeated format indexed by $O(t)$-bit counters. Printing their decimal names and comparing each record costs $O(t)$ time per record using word division by ten. Evaluate the two parity flags by scanning each known data pair in $O(k)$ steps. Use the fixed core verdict on matching files and a complete SAT solver on every format mismatch. This control applies for either fixed core verdict.

## Size of every constant rectangle

Write $\mu$ for the uniform product distribution. For a rectangle $R=A\times D$ of mass $p$ and $B$ any of $D_0,D_1,D_0+D_1$, orthogonality of the matrix with entries $(-1)^{B(x,y)}$ and Cauchy–Schwarz give

$$
  \left|\mathbb E[1_R(-1)^B]\right|\le 2^{-m/2}\sqrt{p}.
$$

Indeed, the square of the inner product of its row-sum vector with $1_A$ is at most $|A|2^m|D|$. On a zero rectangle the pair $(1,1)$ is absent, and on a one rectangle $(0,0)$ is absent. Expand the indicator for the missing pair as one quarter times the product of two factors $1\pm(-1)^{D_j}$. Summing over the rectangle, the three nonconstant characters must cancel its mass. Thus $p\le3\,2^{-m/2}\sqrt p$, so $p\le9\cdot2^{-m}$ for **either** verdict and all offsets. On the whole square each nonconstant character has signed mean $\pm2^{-m}$ by summing over $x$ first. Hence each pair of $D$ bits occurs with probability $1/4+O(2^{-m})$. [Chor and Goldreich on the binary inner product](https://doi.org/10.1137/0217015)

## Replaying prediction errors separately on the two private inputs

Fix an ownership partition compatible with the private input words. Send a fixed-width packet of $O_P(w)$ bits at each handoff, plus a final public halt and decision. A packet includes the live registers and bounded temporaries, the pending micro-instruction and finite-control tags. Packet boundaries and whose turn it is to send can be determined from the public protocol transcript. No local clock is free side information. Each party keeps and updates all of its private memory through all phases. A $T$-step execution yields at most $L_{\max}=O_P((T+1)w)$ bits. [Native ownership simulation](travel-in-actual-sat-ram-runs.md)

Fix a proposed final length $L$ and error set $E\subseteq[L]$ for the two receivers combined. Alice, given only $x$, pretends these are the actual length and errors. At a sending bit she simulates her true part of the protocol. At an incoming bit she predicts it from her information and complements the prediction exactly at indices in $E$. Bob does the same independently on $y$. Discard incomplete or inconsistent local replays. For a candidate completed transcript $\pi$, let $A_\pi$ and $D_\pi$ be the respective sets of inputs reconstructing it. As $\pi$ varies, the row sets are pairwise disjoint, and so are the column sets. If both sides reconstruct $\pi$, then on their combined file the real protocol sends exactly $\pi$, by induction on the bits. The sender's local views and outgoing bits match at every step. Thus $A_\pi\times D_\pi$ is monochromatic. Conversely each genuine run with the specified length and errors lies in one such rectangle.

Lean verifies this equivalence in a binary protocol whose sender can depend on all earlier public bits. For a fixed error pattern each private input is compatible with at most one transcript. [Two private replay proofs](../lean/TwoPrivateHandoffPredictors.lean)

Let $u_\pi,v_\pi$ be the uniform marginal masses of these sets. The rectangle bound gives $u_\pi v_\pi\le9\cdot2^{-m}$. Independence and disjointness give, for this single error pattern,

$$
 \sum_\pi u_\pi v_\pi
 \ \le\ 3\cdot2^{-m/2}\sum_\pi\sqrt{u_\pi v_\pi}
 \ \le\ 3\cdot2^{-m/2}.
$$

Hence for a catalogue of at most $2^d$ partition-predictor triples the probability that any choice has at most $h$ errors within the bit budget is at most

$$
 3\cdot2^{d-m/2}(L_{\max}+1)\sum_{j=0}^h{L_{\max}\choose j}.
$$

For $d\le m/8$ this gives the claimed rates by $\sum_{j\le h}{L_{\max}\choose j}\le(eL_{\max}/h)^h$ for $1\le h\le L_{\max}/2$. Choose a sufficiently small constant in each claimed lower bound. All failure probabilities are then $2^{-\Omega(N)}$. If both predictors receive the actual finite-control headers freely, also encode those $O_P(H)$ bits for $H$ packets. At a linear clock, either there are $\Omega_P(N)$ ownership switches or $\Omega_P(N/\log\log N)$ **word-data bits** are mispredicted even after supplying those headers. At a packed-scan clock the control headers take $o(N)$ bits.

Every payload-bit flip preserves the uniform product distribution. A union bound over the base and its $2m$ neighbors therefore gives the entire local statement on one base. More strongly, in the first coordinate of every consecutive two-bit block the change in $(D_0,D_1)$ when flipping that bit of $x$ is exactly the two-bit block of $y$. For a random $y$, these $m/2$ change vectors are independent uniform elements of $\mathbb F_2^2$. With probability $1-2^{-\Omega(m)}$ each nonzero change occurs $\Omega(m)$ times. Symmetry of $J$ gives the same result for edits on Bob's side. From any $D$ pair there is a nonzero change that reverses its majority verdict with $s$ fixed. Thus there are $\Omega(N)$ opposite neighbors on **each** side, and each neighbor also satisfies the private-prediction lower bound. The base can be chosen in any of the four constant-density $D$ classes, including both classes where it is the arbitrary core that decides the verdict. An edit changes one mathematical input bit and its boundedly many ASCII occurrences. The physical sites for different payload bits are disjoint.

A receiver may know a legal private copy of half the entire data. The lower bound charges what still has to cross that divide on correct executions. A register can carry unpredictable bits as soon as an input word is loaded. This explicit linear-time example therefore establishes a compulsory communication behavior while leaving the unrestricted SAT time bound open.

The finite audit writes and parses 2,048 proper DIMACS files with two two-bit blocks, both fixed core verdicts, and all four offsets. It assembles every physical file from the appropriate words of two independently generated private files and checks satisfiability after each setting of the two padding variables. A separate four-message protocol checks all 256 combinations of private inputs and proposed error masks. The asymptotic encoding, Fourier inequality, and CPU simulation are manuscript proofs. [Byte-level construction and joint replay audit](../audits/private_prediction_sat_handoffs.py)
