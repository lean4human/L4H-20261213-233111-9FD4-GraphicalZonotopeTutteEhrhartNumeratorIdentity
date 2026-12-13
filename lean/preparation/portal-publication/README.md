# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Tutte formula for the h-star polynomial of a graphical zonotope

## Original statement

    Problem 3 asks for an identity between the $h^*$-polynomial and the ordinary Tutte polynomial or the arithmetic Tutte polynomial. Let $Q_G(u)=T_G(1+u,1)$ or $Q_G(u)=M_G(1+u,1)$, and put $a_k=[u^{r-k}]Q_G(u)$ for $0\le k\le r$. The two choices agree for the signed incidence vectors of a graph. Equation (10) and the Ehrhart series give the identity
    
    $$h_G^*(z)=\sum_{j=0}^{r}z^j\sum_{i=0}^{j}(-1)^i\binom{r+1}{i}\sum_{k=0}^{r}a_k(j-i)^k.$$
    
    The term with exponent zero uses $0^0=1$.

## Source or original work

    Xinru Jiang and Yangbiao Zhou, h-star Polynomial of Graphical Zonotope, arXiv:2612.14165v1, 2026. Section 4, Problem 3, printed page 22.

## Definitions and assumptions

    Let $G=(V,E)$ be a finite undirected graph, with each edge occurrence counted separately. The graphical zonotope $Z_G$ is the Minkowski sum of $[e_u,e_v]$ over edges with endpoints $u,v$, where $e_u$ is the coordinate unit vector at $u$. A loop contributes the origin, as in the paper, and the empty sum is the origin. Set $r=|V|-c(G)$ with $c(G)$ the number of connected components. The Ehrhart numerator satisfies $h_G^*(z)=(1-z)^{r+1}\sum_{t\ge0}L_G(t)z^t$, where $L_G(t)=\#(tZ_G\cap\mathbb Z^V)$. The arithmetic Tutte polynomial uses the unweighted signed incidence list in the ambient lattice $\mathbb Z^V$.
