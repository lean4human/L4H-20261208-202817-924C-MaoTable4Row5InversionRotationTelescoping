# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mao’s Foatic Homomesy, Table 4 row 5, on the inversion–rotation telescoping identity

## Original statement

    For a permutation $\pi$, write each cycle with its largest label first, including singleton cycles at fixed points. Order these cycles by increasing largest label. Erasing their parentheses gives the one-line permutation $F(\pi)$. Its inverse $F^{-1}$ recovers the cycles by splitting the word just before each left-to-right maximum.
    
    Let $I$ take the inverse of a permutation. Let $R$ reverse the positions in one-line notation and let $C$ replace each value $i$ by $N+1-i$. Write $Q^2=C\circ R$ for rotation. The inversion–rotation action of row 5 is $\tau=Q^2\circ F^{-1}\circ I\circ F$.
    
    For $i\in\{1,\ldots,N\}$, let $\operatorname{fix}_i(\pi)=[\pi(i)=i]$, with the bracket equal to $1$ if its condition holds and $0$ otherwise. With the specified telescoping function $f=\operatorname{fix}_1$ and constant $c=0$, does the following pointwise identity hold for every positive integer $N$ and every $\pi\in S_N$?
    
    $$
    \operatorname{fix}_1(\pi)-\operatorname{fix}_N(\pi)
    =\operatorname{fix}_1(\pi)-\operatorname{fix}_1(\tau(\pi)).
    $$

## Source or original work

    Peter Mao, Foatic Homomesy, arXiv:2610.40882v1 (2026). Section 7, Table 4, row 5 (inversion–rotation), printed and PDF p. 36. The conjectures are introduced on p. 35. The action and statistic are defined in Definitions 2.4 and 2.8–2.11, with the telescoping identity in Lemma 4.1.

## Definitions and assumptions

    Let $N$ be a positive integer and $\pi$ any permutation of $\{1,\ldots,N\}$.
