# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Dinov’s conjecture on uniqueness of saturation under phase equipartition

## Original statement

    For every integer $n\ge 2$, real entropy threshold $s$, and joint action density $r$ on $(0,\infty)^n$, consider the states of entropy at least $s$ whose joint action marginal is $r$. Suppose this class contains a phase-equipartitioned product state $G$. Whenever the covariance of $G$ lies on a symplectic orbit with all frequencies equal to some $\nu>0$, does $G$ attain $u_j(G)=\nu$ for every $j$? Is $G$ the unique state in the class that simultaneously attains the bounds of Problem Three point Seventeen, part b? In detail, for each $\nu>0$, if a state $F$ in the class has all symplectic frequencies equal to $\nu$ and $u_j(F)=\nu$ for all $j$, must $F$ and $G$ have the same probability law?

## Source or original work

    Ivo D. Dinov (2026). Kime-Representation Formulations of Three Open Problems in the Foundations of Classical Mechanics: Uncertainty, Invariant Entropy, and Directional Degrees of Freedom. Section Three point Five, Conjecture Three point Twenty-Two, clause three, page thirteen.

## Definitions and assumptions

    A state has a nonnegative probability density $f$ on $\mathbb T^n\times(0,\infty)^n$, with $\mathbb T=\mathbb R/(2\pi\mathbb Z)$. The reference measure is $d\boldsymbol\theta\,d\mathbf J$, where each angle has length measure of total mass $2\pi$ and the positive actions have Lebesgue measure. Its entropy is $S[f]=-\int f\log f\,d\boldsymbol\theta\,d\mathbf J$, with $0\log 0=0$. The action marginal is the joint pushforward under the projection onto $\mathbf J$.
    
    Use the actual Cartesian law obtained by pushing the state forward under
    $$(q^j,p^j)=\bigl(\sqrt{2J_j}\sin\theta_j,\sqrt{2J_j}\cos\theta_j\bigr).$$
    The Cartesian coordinates have finite second moments and their full covariance matrix $\Sigma_f$ is positive definite. For the $j$th pair, $u_j(f)=\sqrt{\det((\Sigma_f)_{jj})}$, where $(\Sigma_f)_{jj}$ denotes its two-by-two principal block and the determinant is taken on that block. Equal symplectic frequencies $\nu>0$ mean there exists a real matrix $A$ with $A\Omega A^{\mathsf T}=\Omega$ and $A\Sigma_f A^{\mathsf T}=\nu I_{2n}$, where $\Omega$ is block diagonal in pair order with each block $\begin{pmatrix}0&1\\-1&0\end{pmatrix}$.
    
    A phase-equipartitioned product state has density $r(\mathbf J)/(2\pi)^n$ almost everywhere, where $r(\mathbf J)=\prod_{j=1}^{n}r_j(J_j)$ almost everywhere for one-dimensional probability densities $r_j$. The same lower entropy threshold applies to both states. The probability law determines the state up to null sets.
