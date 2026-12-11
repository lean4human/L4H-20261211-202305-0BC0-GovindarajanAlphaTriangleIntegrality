# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Govindarajan’s conjecture on integrality of the alpha triangle

## Original statement

    Prove that every entry of Govindarajan’s alpha triangle is an integer. For all nonnegative integers $m$ and $z$,
    $$
    \alpha_{m,z}\in\mathbb{Z}.
    $$

## Source or original work

    Suresh Govindarajan, Notes on higher-dimensional partitions, arXiv preprint version one, 20 March 2012. Section Three, subsection One, Conjecture Three dot One and the preceding Equation Three dot One, printed page sixteen.

## Definitions and assumptions

    For nonnegative integers $m$ and $r$, let $A_m(r)=a_{m+r+1,r}$ count the finite coordinatewise lower ideals of $\mathbb{N}^r$ containing the origin, the $r$ labelled unit vectors and exactly $m$ additional lattice points. The count distinguishes diagrams on the labelled axes.
    
    Let $g_m$ be the unique polynomial over $\mathbb{Q}$ of degree at most $2m$ whose value at every nonnegative integer $r$ is $(2m)!!\,A_m(r)$, with $(2m)!!=2^m m!$. Define the row by
    $$
    g_m(X)=\sum_{z=0}^{2m}\alpha_{m,z}\,X^{2m-z}.
    $$
    Set $\alpha_{m,z}=0$ for $z>2m$. The indexing includes $m=0$ and $z=0$.
