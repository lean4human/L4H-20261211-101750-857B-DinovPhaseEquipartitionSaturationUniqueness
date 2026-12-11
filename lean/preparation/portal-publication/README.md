# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Dinov’s conjecture on uniqueness of saturation under phase equipartition

## Original statement

    For every integer $n\ge 2$, real entropy threshold $s$, and joint action density $r$ on $(0,\infty)^n$, consider the states of entropy at least $s$ whose joint action marginal is $r$. Suppose this class contains a phase-equipartitioned product state $G$. Is $G$ the unique state in the class that simultaneously attains the bounds of Problem Three point Seventeen, part b? Must $G$ itself have a common symplectic frequency $\nu_G>0$ and satisfy $u_j(G)=\nu_G$ for every $j$? If a state $F$ in the class has a common symplectic frequency $\nu_F>0$ and satisfies $u_j(F)=\nu_F$ for every $j$, must $F$ have the same action–angle probability law as $G$?

## Source or original work

    Ivo D. Dinov (2026). Kime-Representation Formulations of Three Open Problems in the Foundations of Classical Mechanics: Uncertainty, Invariant Entropy, and Directional Degrees of Freedom. Section Three point Five, Conjecture Three point Twenty-Two, clause three, page thirteen.

## Definitions and assumptions

    A state has a measurable probability density $f$ on $\mathbb T^n\times(0,\infty)^n$ that is nonnegative almost everywhere. Use the angular representatives in $[-\pi,\pi)$ for $\mathbb T=\mathbb R/(2\pi\mathbb Z)$. The reference measure is $d\boldsymbol\theta\,d\mathbf J$, where each angle has length measure of total mass $2\pi$ and the positive actions have Lebesgue measure. Its entropy is $S[f]=-\int f\log f\,d\boldsymbol\theta\,d\mathbf J$, with $0\log 0=0$, and $f\log f$ must be integrable. The action marginal is the joint pushforward under the projection onto $\mathbf J$. The prescribed density $r$ is measurable, nonnegative almost everywhere, and normalized for the positive-action reference measure.
    
    Use the actual Cartesian law obtained by pushing the state forward under
    $$(q^j,p^j)=\bigl(\sqrt{2J_j}\sin\theta_j,\sqrt{2J_j}\cos\theta_j\bigr).$$
    The Cartesian coordinates have finite second moments and their full covariance matrix $\Sigma_f$ is positive definite. For the $j$th pair, $u_j(f)=\sqrt{\det((\Sigma_f)_{jj})}$, where $(\Sigma_f)_{jj}$ denotes its two-by-two principal block and the determinant is taken on that block. Equal symplectic frequencies $\nu>0$ mean there exists a real matrix $A$ with $A\Omega A^{\mathsf T}=\Omega$ and $A\Sigma_f A^{\mathsf T}=\nu I_{2n}$, where $\Omega$ is block diagonal in pair order with each block $\begin{pmatrix}0&1\\-1&0\end{pmatrix}$.
    
    A phase-equipartitioned product state has density $r(\mathbf J)/(2\pi)^n$ almost everywhere, where $r(\mathbf J)=\prod_{j=1}^{n}r_j(J_j)$ almost everywhere for one-dimensional probability densities $r_j$. Both states must meet the same entropy floor and have joint action marginal $r$. Attainment uses each state’s own common symplectic frequency. For $G$, existence of such a frequency is part of the conjecture. Equality of the action–angle probability laws identifies densities up to null sets.

## Source attribution

Authors: Ivo D. Dinov

Location: Section Three point Five, Conjecture Three point Twenty-Two, clause three, page thirteen. The cited bound is Problem Three point Seventeen, part b, page eleven.

Ivo D. Dinov posed the clause. The fixed Trureturing Blueprint credits the fourth-harmonic counterexample to Wenlin Zhang, Haobo Ma and Ivo D. Dinov.

Previous manuscript commit: `a9dfbf0dc2360325bdafb36933390d708b721a73`

## 中文题面

任取整数 $n\ge 2$、实数熵阈值 $s$ 和 $(0,\infty)^n$ 上的联合作用量密度 $r$。考虑熵至少为 $s$ 且联合作用量边缘密度为 $r$ 的状态。设这个类中存在相位均分乘积态 $G$。$G$ 是否是该类中唯一同时达到问题三点十七第二款各自由度界的状态？$G$ 自身是否必有某个共同的辛频率 $\nu_G>0$，且对每个 $j$ 均有 $u_j(G)=\nu_G$？若类中某状态 $F$ 有某个共同的辛频率 $\nu_F>0$，且对每个 $j$ 均有 $u_j(F)=\nu_F$，那么 $F$ 的作用量–角变量概率律是否必与 $G$ 相同？

## 中文假设

状态由 $\mathbb T^n\times(0,\infty)^n$ 上的可测、几乎处处非负的概率密度 $f$ 给出。环面因子 $\mathbb T=\mathbb R/(2\pi\mathbb Z)$ 的角变量取代表元区间 $[-\pi,\pi)$。参考测度为 $d\boldsymbol\theta\,d\mathbf J$，每个角变量取总质量为 $2\pi$ 的角长测度，正作用量取勒贝格测度。熵为 $S[f]=-\int f\log f\,d\boldsymbol\theta\,d\mathbf J$，约定 $0\log 0=0$，并要求 $f\log f$ 可积。作用量边缘是投影到 $\mathbf J$ 得到的联合推前概率律。给定的密度 $r$ 可测、几乎处处非负，且关于正作用量的参考测度归一化。

将状态经下式推前，得到实际的直角坐标概率律
$$(q^j,p^j)=\bigl(\sqrt{2J_j}\sin\theta_j,\sqrt{2J_j}\cos\theta_j\bigr).$$
各直角坐标的二阶矩有限，完整协方差矩阵 $\Sigma_f$ 正定。第 $j$ 个自由度的不确定度为 $u_j(f)=\sqrt{\det((\Sigma_f)_{jj})}$，其中 $(\Sigma_f)_{jj}$ 是该坐标对的二阶主对角块。全部辛频率等于 $\nu>0$ 指存在实矩阵 $A$，使 $A\Omega A^{\mathsf T}=\Omega$ 且 $A\Sigma_f A^{\mathsf T}=\nu I_{2n}$。这里 $\Omega$ 以坐标对为单位作块对角排列，每块为 $\begin{pmatrix}0&1\\-1&0\end{pmatrix}$。

相位均分乘积态的密度几乎处处等于 $r(\mathbf J)/(2\pi)^n$，其中 $r(\mathbf J)=\prod_{j=1}^{n}r_j(J_j)$ 几乎处处成立，各 $r_j$ 均为一维概率密度。两态须满足同一熵下界，并共享同一个联合作用量边缘密度 $r$。达到等号以各状态自身的共同辛频率为准。对 $G$ 而言，这个频率的存在性是猜想的一部分。作用量–角变量概率律相等即密度几乎处处相等。
