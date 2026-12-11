# Dinov’s conjecture on uniqueness of saturation under phase equipartition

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

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

# Lean4Human Proof Workspace

**English** · [简体中文](#简体中文)

Use this template to host one mathematical proposition `P`. The target registry starts empty. A maintainer registers the source, its exact location and the Lean statement. Contributors can then submit a proof of either `P` or `¬ P`. To see which versions of the Books template and the Mathesis layer are installed, run `./tbook template status` from the repository root.

Browse the Lean4Human problem catalog. [English catalog](https://lean4human.org/en/problems) · [简体中文题库](https://lean4human.org/zh/problems)

## Set up a workspace

The template already contains the proof workflows and pinned Lean environment. If you used **Use this template** to create a repository, bind the empty registry and both tool configuration files to its repository name before registering a target. Then check the installed layout from the repository root. [Instance setup](PROJECT.md#merge-rules-for-proof-prs) · [How to register a proposition](lean/PROPOSITION.md)

```sh
bash docs/layer-mathesis/mathesis check --layout-only
```

The layout check reads `lean/targets.json`. With an empty registry, it reports `workspace-installed` and `research_ready: false`. Proof submissions open once the maintainer registers the target and marks it ready. The proposition is undecided while there is no verified solution, including after a failed build. A verified proof of the proposition gives `proved`. A verified proof of its negation gives `disproved`.

A proof can opt into the official trureturing library. The proof workflow resolves the version requested in the solution. [Choose an upstream version](lean/PROOF_SUBMISSION.md#use-a-theorem-from-trureturing)

## Try the examples

- Copy the Mathesis LaTeX manuscript to your writing directory and supply your authors, statement and references. [Sample manuscript](docs/layer-mathesis/manuscript/note.tex)
- With Lean installed, run `lake exe cache get && lake build Solution` inside `lean/demo/` to compile a proof of the binomial square identity for all integers. The demo is a standalone practice exercise. [Demo statement](lean/demo/Target.lean) · [Worked proof](lean/demo/Solution.lean)

## Submit a proof

1. Find the ready target ID and source location in `lean/targets.json`. Read the exact proposition in `lean/targets/<id>/Target.lean`.
2. To prepare a local editor workspace, run `bash docs/layer-mathesis/mathesis harness paper-prepare . <id>` from the repository root, using the registered ID.
3. Import `Target` in `lean/proofs/<id>/Solution.lean`. To prove the proposition, declare `wishpool_solution : wishpool_target_prop`. To disprove it, declare `wishpool_disproof : ¬ wishpool_target_prop`. If you have a counterexample, use it to derive the negation in Lean. Place any helper modules under `lean/proofs/<id>/Modules/`.
4. Enable Actions in your fork and push the branch containing your solution and helpers. In your fork’s Actions tab, open the **Paper target contribution** run for the commit you pushed and check the **Fork proof precheck** job. Once it passes for your latest commit, open a pull request against `main`. If you opened one early, close it and open a new PR from the same branch. You can also reopen the original PR to keep its discussion. Read **Mathesis paper proof** on the current PR commit. Open the linked run to see the original proof receipt. In a Lean4Human topic, the portal records whether Lean verified the proposition or its negation.

For a worked submission and the repository's branch and PR conventions, see the [proof submission guide](lean/PROOF_SUBMISSION.md) and [contributing guide](PROJECT.md#contributing). Contributors confirm CC BY 4.0 for original proof contributions in the PR body. [Content contribution terms](PROJECT.md#content-contribution-terms)

In a Lean4Human topic repository, the first verified proof or disproof merged into protected `main` settles the proposition. Lean4Human permanently records the author's GitHub identity in its ledger using the account's immutable numeric ID, and the author becomes the topic maintainer. After that merge, only the first author or users with write, maintain, or admin access to the topic repository may submit CI-verified updates. Lean4Human automatically closes PRs targeting `main` from other authors. [Attribution and merge rules](https://github.com/the-omega-institute/lean4human/issues/133)

Learn how Lean4Human verifies and credits proofs, and see who contributed the first accepted solutions. [Lean4Human Story](https://lean4human.org/en/story) · [Community Honors Leaderboard](https://lean4human.org/en/leaderboard)

Link the GitHub account you use to submit proofs to see your first accepted solutions and later verified PRs under **My verified solutions**. [Account](https://lean4human.org/en/account)

To correct credit for a proof or disproof, select **Report an attribution error on GitHub (public)** on its problem page.

In the A008365 example, the maintainer registered Detlefs's conjecture and a contributor used 17 as a counterexample. The solution-only PR received a `disproved` receipt. GitHub blocked a separate PR that also changed the target. [Registered proposition](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/2) · [Verified disproof](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/4) · [Rejected target change](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/5)

## 简体中文

[English](#lean4human-proof-workspace) · **简体中文**

这个模板为每个下游项目接收一个命题 `P`。模板自带空的目标登记表。创建项目后，维护者提交命题原文、出处和 Lean 陈述，贡献者可以用 Lean 证明 `P` 或 `¬ P`。克隆后，在仓库根目录用 `./tbook template status` 查看书库和 Mathesis 两层的安装状态。

可在 Lean4Human 题库浏览命题。[简体中文题库](https://lean4human.org/zh/problems) · [English catalog](https://lean4human.org/en/problems)

### 初始化与本地检查

模板已包含证明工作流和固定版本的 Lean 环境。手动从模板建仓后，先将空的命题登记表和两份工具配置绑定到新仓，再从仓库根目录检查布局。[实例初始化](PROJECT.md#命题-pr-的合并规则) · [命题准备指南](lean/PROPOSITION.md)

```sh
bash docs/layer-mathesis/mathesis check --layout-only
```

布局检查读取 `lean/targets.json`。登记表为空时，安装报告为 `workspace-installed`、`research_ready: false`。维护者登记并开放唯一命题后才接受证明。登记后，解答可以暂空，结论为待定。Lean 验证原命题后记为成立（`proved`），验证同一命题的否定后记为不成立（`disproved`）。编译失败时仍为待定。

解答可以按需启用 trureturing 官方库。证明工作流在验证本次提交时解析解答指定的版本。[选择上游版本](lean/PROOF_SUBMISSION.md#使用-trureturing-定理)

### 本地样稿与 Lean demo

- `docs/layer-mathesis/manuscript/note.tex` 是 Mathesis 的 LaTeX 样稿。复制到自己的写作目录，填写实际作者、陈述和参考文献。
- `lean/demo/` 是初始化安装的独立 Lean 练习。已安装 Lean 的贡献者可以在该目录运行 `lake exe cache get && lake build Solution`，编译对任意整数成立的完全平方公式。这个练习的命题与解答只用于演示。[命题](lean/demo/Target.lean) · [解答](lean/demo/Solution.lean)

### 提交证明

1. 从 `lean/targets.json` 找到已开放的命题 ID 与原文定位，并阅读 `lean/targets/<id>/Target.lean`。
2. 可在仓库根目录运行 `bash docs/layer-mathesis/mathesis harness paper-prepare . <id>` 生成供编辑器使用的 Lake 工作区。将 `<id>` 换成登记表中的 ID。
3. 在 `lean/proofs/<id>/Solution.lean` 导入 `Target`，选择一个方向。证明原命题时声明 `wishpool_solution : wishpool_target_prop`，否证时声明 `wishpool_disproof : ¬ wishpool_target_prop`。给出反例时，用它推出原命题的否定。需要辅助模块时放在 `lean/proofs/<id>/Modules/`。
4. 在自己的 fork 启用 Actions，推送只包含解答及辅助模块的分支。在 fork 的 Actions 页面打开本次提交的 **Paper target contribution** 运行，确认最新提交的 **Fork proof precheck** 通过后，向题仓的 `main` 发起 PR。如果已经提前开了 PR，关闭后从同一分支新开一个即可。想保留讨论，也可以重新打开原 PR。查看当前提交的 **Mathesis paper proof** 检查结果。打开对应运行可查看原始回执。在 Lean4Human 题仓中，门户记录 Lean 验证的是原命题还是其否定。

具体示例见 [Mathesis 解答提交指南](lean/PROOF_SUBMISSION.md)。提交人在 PR 正文确认对原创证明贡献采用 CC BY 4.0。[内容共创协议](PROJECT.md#内容共创协议) · [贡献与协作规范](CONTRIBUTING.md)

在 Lean4Human 题仓中，首个通过验证并合入受保护 `main` 分支的证明或否证确定命题的结论。Lean4Human 用作者 GitHub 账号不可变的数字 ID 将其身份永久记入账本，作者成为题仓维护者。此后，只有首证作者或拥有该题仓 `write`、`maintain` 或 `admin` 权限的用户可以提交经 CI 验证的更新。Lean4Human 会自动关闭其他作者发往 `main` 的 PR。[署名与合并规则](https://github.com/the-omega-institute/lean4human/issues/133)

了解 Lean4Human 如何核验证明和记录署名，也可以查看首证贡献者。[Lean4Human 的故事](https://lean4human.org/zh/story) · [社区荣誉榜](https://lean4human.org/zh/leaderboard)

绑定提交证明时使用的 GitHub 账户，即可在「我的已验证解答」中查看获接纳的首解和后续通过验证的 PR。[用户中心](https://lean4human.org/zh/account)

如需更正证明或否证的署名，请在对应题页选择「向 GitHub 公开反馈署名错误」。

A008365 示例先固定 Detlefs 猜想，再用 17 构造反例。只提交解答的 PR 得到了 `disproved` 回执；另一条 PR 同时改动了目标文件，GitHub 阻止了合并。[登记命题](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/2) · [提交否证](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/4) · [拒绝改题](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/5)
