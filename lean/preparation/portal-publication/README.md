# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Egge’s Conjecture 10.13 on the binomial transform of Catalan numbers for Fishburn permutations

## Original statement

    Write a permutation of $[n]=\{1,\ldots,n\}$ in one-line notation as $\pi_1\cdots\pi_n$. It is Fishburn if there are no indices $1\le i<i+1<j\le n$ with $\pi_i=\pi_j+1<\pi_{i+1}$. A permutation avoids a classical pattern if it has no subsequence of the same length and relative order as the pattern. Let $F_n(B)$ denote the set of Fishburn permutations of $[n]$ avoiding every pattern in $B$.
    
    For every integer $n\ge1$, Egge conjectures that
    $$|F_n(2413,2431)|=|F_n(2431,3241)|=\sum_{k=1}^{n}\binom{n-1}{k-1} C_{n-k},$$
    where $C_m=\frac{1}{m+1}\binom{2m}{m}$ is the $m$th Catalan number.

## Source or original work

    Eric S. Egge, Pattern-Avoiding Fishburn Permutations and Ascent Sequences, arXiv:2208.01484v1 (2022), §10, Conjecture 10.13, p. 37. Section 1 (pp. 1 and 3) gives the definitions. Egge reports verification through n = 14. Gil and Weiner proved the same formula for the single-pattern class F_n(1342).

## Definitions and assumptions

    The length n is a positive integer. The Fishburn restriction requires adjacent positions and consecutive values as specified in the statement. Occurrences of 2413, 2431 and 3241 use subsequences whose selected positions may have gaps.
