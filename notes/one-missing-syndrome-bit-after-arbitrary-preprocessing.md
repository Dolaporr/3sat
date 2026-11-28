# Saving one syndrome bit forces raw probes on matching SAT files

Let $A$ be a public binary $r$-by-$n$ matrix of rank $r$ whose row space has minimum distance $\Delta$. A deterministic preprocessor sees $x\in\mathbb F_2^n$ and retains an arbitrary $s$-bit string. After the proposed output $y$ is disclosed, its verifier may read raw data bits adaptively and compute without charge. It must give the correct answer to the single question $Ax=y$ on every $(x,y)$ with the honest advice for $x$. Let $\gamma_t$ be the fraction of uniform $x$ on which the matching query $y=Ax$ accepts after at most $t$ distinct raw data bits. No clock is imposed on any other execution.

Put $k=\Delta-1$ and $U=\sum_{j=0}^{t}2^j\binom nj$, where $1\le t\le n$. There are absolute constants $c,C>0$ such that for $k\ge6t$,
$$
             \gamma_t\ \le\ 2^{s-r}\bigl(1+C U^4 2^{-c k/t}\bigr).
$$
In particular, for a binary code of constant positive relative distance, there is an absolute-scale threshold $t=c_0\sqrt{n/\log n}$, with $c_0>0$ depending on the relative distance, at which $r-1$ cached bits leave at least $1/2-o(1)$ of matching inputs needing more than $t$ probes. A uniformly fast scheme needs **all $r$ bits** in this range. Storing $Ax$ achieves zero additional raw probes. These are binary bits of information and the cache can be an arbitrary nonlinear function of $x$. [Single equality verdict and Fourier bounds](affine-certificates-of-words-at-a-sat-cut.md) · [Probe bound independent of the ambient dimension](sunflowers-of-cheap-syndrome-transcripts.md) · [Bazzi's bounded-independence theorem](https://doi.org/10.1137/070691954)

## Cylinder tests belonging to different answers

Fix a cache value $a$. For a proposed syndrome $y$, take every honestly attained accepting transcript using at most $t$ distinct raw bits. Mark its cylinder of queried bits and answers. Repeated reads use the original answers, and all probe addresses along the path are determined by $a,y$ and the previous replies. Thus every point of the cylinder follows that same accepting path when supplied with $a,y$. Let $E_y$ be the union of the marked cylinders for $y$, with duplicate terms removed. Different $y$ cannot share a marked term. A genuine cheap input that marked the term for $y$ has advice $a$, and sharing it with $y'\ne y$ would make that input accept the wrong challenge. There are at most $U$ marked terms in total, each of width at most $t$, and at most $U$ represented syndromes.

A matching input counted for this value of $a$ belongs to exactly one of the $E_y$. The exclusive region for $y$ has indicator
$$
         G_y=\mathbf1_{\bigcup_z E_z}-\mathbf1_{\bigcup_{z\ne y}E_z}.
$$
Both unions are disjunctive normal forms with at most $U$ terms of width at most $t$. On uniform data their exclusive regions are disjoint, so $\sum_y\Pr[G_y]=\Pr[\text{exactly one }E_y]\le1$.

Write $\mu_y$ for the uniform measure on $Ax=y$. It is unbiased and $k$-wise independent. Indeed, if the projection of $\ker A$ onto at most $k$ coordinates were a proper subspace, some nonzero row of $\operatorname{row}A$ would be supported on those coordinates. Translating the kernel preserves uniformity of every such projection. Each fiber has mass $2^{-r}$. If every width-$t$, $U$-term DNF has bias at most $\varepsilon$ on every $\mu_y$, then $|\Pr_{\mu_y}[G_y]-\Pr[G_y]|\le2\varepsilon$. Hence the fraction of all inputs that can be cheap for this particular cache value is at most $2^{-r}(1+2U\varepsilon)$. Sum over the $2^s$ cache values. These hypothetical predicates on incorrect advice need never be run to completion. Only finite honest accepting paths generated the marked terms.

## Dependence on width

Razborov's Lemma 6 and Theorem 7 give the following bound for an $M$-term DNF of width at most $t$, under $k$-wise independence:
$$
  \operatorname{bias} \ \le\ M^3
       \max_G \operatorname{energy}\!\left(G;\left\lfloor(k-t)/2\right\rfloor-t\right).
$$
Here $G$ ranges over $M$-term width-$t$ DNFs and energy is the least mean-squared error of an approximating polynomial up to the stated degree under uniform inputs. The Fourier tail bound from Håstad's switching lemma gives $\operatorname{energy}(G;d)\le C_1 2^{-c_1 d/t}$ for absolute constants. For $k\ge6t$ we have $\lfloor(k-t)/2\rfloor-t\ge k/4-1$, which gives the displayed quantitative result with $M=U$. The width-free theorem of Bazzi by itself also gives $\varepsilon\le U^{O(1)} 2^{-\Omega(\sqrt k)}$, resulting in the weaker sufficient scale $t=O(\sqrt\Delta/\log n)$ for constant relative distance. [Razborov, Lemma 6 and Theorem 7](https://people.cs.uchicago.edu/~razborov/files/bazzi.pdf) · [Switching lemma Fourier tail, Fact 6](https://arxiv.org/pdf/2109.04525)

More precisely, for a desired slack $0<\eta\le1$, it suffices that $CU^4 2^{-ck/t}\le\eta$. Then $\gamma_t\le 2^{s-r}(1+\eta)$. Taking $k\ge C_2 t[ t\log_2(2en/t)+\log_2(2/\eta)]$ suffices, by $U\le2^t(en/t)^t$. For fixed relative distance and $t=\lfloor c_0\sqrt{n/\log n}\rfloor$, taking $c_0$ sufficiently small gives $\eta=o(1)$. The case $t=0$ is immediate from the raw-probe-free transcript and gives $\gamma_0\le2^{s-r}$.

## Native words and ordinary files

If there are $m$ original data-word locations and each word depends on at most $b$ binary data coordinates, a transcript with at most $u$ distinct raw word reads gives a cylinder union as follows. For each tuple of raw word answers refine the corresponding predicate into full assignments on the coordinates on which these words depend. Across all marked transcripts the total number of possible elementary terms is at most
$$
          U_{\rm word}=\sum_{j=0}^{u}\binom mj 2^{bj}.
$$
Every elementary term has width at most $bu$. Retain only terms containing some honest cheap witness for the specified advice and challenge. Distinct labels still cannot share a retained term, and no honest cheap matching input is lost. This version assumes public coordinate dependence for each raw word is fixed independently of the challenge, as in physically separated data and query blocks. The same proof now uses $(U,t)=(U_{\rm word},bu)$. A partial first or final raw word can simply be included in the public layout. Overwritten raw words need only their original reads before their first suffix write, since subsequent responses can be replayed from the suffix work.

For ordinary proper 3-CNF use a public feed-forward XOR circuit for $Ax$, enforce all gate relations and pin its inputs and compared outputs by equal-length choices of variable names. Fixed public clauses can separate the data symbols so that a logarithmic-width RAM word depends on at most one of them. Rereads, data-independent file bits, the circuit description and the entire proposed $y$ may be free. A globally correct SAT solver used with an $s$-bit summary of the data and raw post-disclosure access must still decide correctly on all such files, so the bound applies to its matching executions. A constant-rate, linear-distance binary code with a linear-size shared circuit gives $N=\Theta(n\log n)$ physical bits in this layout. The one-missing-bit bound is then $\Omega(\sqrt N/\log N)$ raw word probes on at least $1/2-o(1)$ of matching files. An unrestricted cold RAM can retain or evaluate all $r$ syndrome bits. Extracting a smaller usable state from an arbitrary native execution is a separate requirement. [Linear circuits and the SAT encoding](quadratic-conditional-degree-with-linear-shared-circuits.md)

This is a deterministic systematic data structure with all redundancy bits available for free. The query-with-sketch framework of Borowiecki and coauthors also studies free preprocessing summaries. Its Theorem 1 uses min-entropy of a vector of answers to a fixed query sequence. Here the query is a full proposed syndrome and the guarantee concerns the affirmative diagonal of this single verdict. [Systematic data structures and query sequences](https://doi.org/10.4230/LIPIcs.CCC.2026.41)

The exclusive-region transfer and the combination with DNF fooling are manuscript arguments. The audit checks the exclusive-region equality and its error accounting on a punctured simplex code over deliberately overlapping cylinder families. Priority for this cache formulation has not been established. [Finite audit](../audits/one_syndrome_membership_with_cache.py)
