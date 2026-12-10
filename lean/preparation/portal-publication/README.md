# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    DeWitt–Keith Conjecture 1 on Rank Parity for Partitions into Two Part Sizes

## Original statement

    Write a partition into exactly two distinct part sizes as $\lambda=(\lambda_1^{m_1},\lambda_2^{m_2})$, with $\lambda_1>\lambda_2>0$ and positive multiplicities $m_1,m_2$. Its weight is $\lambda_1m_1+\lambda_2m_2$. Dyson’s rank and the proposed rank are
    $$\operatorname{rk}(\lambda)=\lambda_1-m_1-m_2,\qquad \operatorname{rk}_2(\lambda)=\lambda_1+\lambda_2-2m_1-m_2.$$
    
    For every nonnegative integer $n$, prove that the numbers of partitions of $An+B$ with even $\operatorname{rk}_2$ and with odd $\operatorname{rk}_2$ are each divisible by $4$ for every pair $(A,B)$ in
    $$\{(16,14),(36,30),(72,42),(196,70),(252,114)\}.$$
    
    Prove the same two divisibilities for Dyson’s rank $\operatorname{rk}$ on the four progressions given by $(A,B)\ne(16,14)$.

## Source or original work

    Eli R. DeWitt and William J. Keith, Combinatorial Proof of a Congruence for Partitions into Two Sizes of Part, arXiv:2507.13566v1 (17 July 2025), doi:10.48550/arXiv.2507.13566. §5, Conjecture 1, printed and PDF p. 8. The frequency convention is in §2, printed and PDF p. 2.

## Definitions and assumptions

    The two part sizes are distinct positive integers and are listed in decreasing order. Both multiplicities are positive integers. The index $n$ starts at $0$. Both ranks are integers, and their parity is their remainder modulo $2$. In the Lean count at weight $N$, the sizes and multiplicities are each bounded by $N$, as follows from $\lambda_1m_1+\lambda_2m_2=N$ and positivity.
