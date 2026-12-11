# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Prime-shift divisibility for three-hit ménage numbers

## Original statement

    For each integer $n\ge 3$, let $a(n)$ be the coefficient of $t^3$ in the ménage hit polynomial
    
    $$
    U_n(t)=\sum_{k=0}^n \frac{2n}{2n-k}\binom{2n-k}{k}(n-k)!(t-1)^k.
    $$
    
    This is the term in row $n$ and column $n-3$ of OEIS A058087, whose rows list coefficients in descending order of degree. It defines the sequence OEIS A000159.
    
    Mark van Hoeij conjectured that for every integer $n\ge 3$ and every prime $p\ne 3$,
    
    $$
    p\mid \bigl(a(n)+2a(n+p)+a(n+2p)\bigr).
    $$

## Source or original work

    Mark van Hoeij, OEIS entry A000159, third entry in the Formula section, June 10, 2019. The Name and Offset sections specify the sequence and its starting index.

## Definitions and assumptions

    The index $n$ is an integer at least $3$. The number $p$ is prime and differs from $3$. Divisibility is in the integers.
