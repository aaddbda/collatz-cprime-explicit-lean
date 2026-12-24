# Route B (`collatz-cprime-explicit-lean`) arXiv 投稿检查清单

- **主分类 / 交叉分类**：`math.NT`（Number Theory）主投，`cs.LO`（Logic in Computer Science）交叉分类
- **手稿文件**：[route_b_cprime_explicit.tex](route_b_cprime_explicit.tex)（单文件自包含，内联 `thebibliography`，13 篇参考文献，无外部图片或 BibTeX 依赖）
- **本地预览 PDF**：[route_b_cprime_explicit.pdf](route_b_cprime_explicit.pdf)（Tectonic 零错误、零警告、零 Overfull / Underfull `\hbox`）
- **对应公开仓库**：[`aaddbda/collatz-cprime-explicit-lean`](https://github.com/aaddbda/collatz-cprime-explicit-lean)（Release `v1.0.0`）
- **学术边界声明**：
  - 所有定理均围绕 $\mathbb{Z}$ 上剪枝逆树分支计数 $N_k(a)$、有限群碰撞能量、定量信息论与证明挖掘屏障展开；**无条件正向 Collatz 停时奇数密度与全 $\mathbb{N}$ 密度增量为 `0`**。
  - 全链路仅余 **1 处 `sInf Rates`** 开归纳调用（`collision_bound_via_single_sInf`），且下游 `RawStrips → GroupRecovery → OneInput → CPrime` 接线尚未完成，**不声称已给出 `C'` 的完整数值对 $(c_0, C_0)$**。
  - 明确区分“理论原始递归显式可算”与“人类可读紧数值界”。

---

## 投稿表单元数据（可直接复制）

- **Title**：
  `Quantitative Constructivization of Pruned Inverse-Tree Collision Bounds and Barriers in Lean 4`
- **Authors**：
  `Wangchaohong Ke`（单位：`East China University of Science and Technology`，邮箱：`kewangchaohong@gmail.com`）
- **Primary / Cross-list**：
  Primary: `math.NT`; Cross-list: `cs.LO`
- **MSC 2020**：
  `11B83, 68V20, 94A17, 03F60`
- **Comments**：
  `Formalized in Lean 4.36.0 (Mathlib v4.36.0, locked by lake-manifest.json): 5 modules, 6,078 lines, 343 public theorems/lemmas (313 bare + 30 attribute-prefixed; 3 zero-axiom), zero sorry, zero native_decide, zero custom axioms. Includes five multi-threaded C++17 audits totaling ~6.88e8 samples/classes/words with 0 overflows and 0 violations. Code and receipts: https://github.com/aaddbda/collatz-cprime-explicit-lean/releases/tag/v1.0.0`

### Plain-text Abstract（无 LaTeX 宏）

> Let T(x) = x/2 (x even) and T(x) = (3x+1)/2 (x odd) denote the shortcut Collatz map on Z, and let N_k(a) count integers x not divisible by 3 with T^k(x) = a. The recent Lean 4 formalization singletaps/collatz-inverse-tree-growth (commit abebb367, December 2026) proves the Applegate-Lagarias conjecture C' non-constructively: there exist 0 < c < C with c(4/3)^k < N_k(a) < C(4/3)^k for all k >= 0 and 3 not dividing a. We present a modular, zero-sorry, zero-custom-axiom Lean 4.36.0 constructivization (5 modules, 6,078 lines, 343 public theorems and lemmas) targeting the finite-group collision-bound core of that argument. Specifically, we: (i) extract the two-segment collision factorization and explicit strict rate-drop lemma over Z/3^m Z (InverseTreeCollision.lean); (ii) eliminate IsCompact.exists_isMinOn from entropic rigidity via elementary Pinsker, max-atom, and Fannes-Audenaert inequalities, yielding closed-form uniformRigidConst(K, alpha) (ExplicitRigid.lean); (iii) eliminate IsCompact.exists_isMaxOn from the character-sum phase gap via adjacent word swaps and bounded Bezout coefficients, proving letterModulus(d, j, x) <= exp(-1/(4 * 162^d)) for 0 < j < d and 1/(2 * 3^d) <= |x| <= 1/2 (ExplicitPhaseGap.lean); (iv) wire ExplicitRigid directly through an explicit Gibbs/projection layer (ExplicitUniform.lean) into a Filter.atTop-free quantitative no_rate chain (ExplicitNoRate.lean), removing all external NoiseRegime assumptions and isolating the sole remaining non-constructive step to a single sInf open-induction call (collision_bound_via_single_sInf); and (v) prove a formal proof-mining negative control (open_induction_rate_barrier) ruling out naive single-point iteration while distinguishing full-modulus bar recursion and Tao-style finitary metastability. Five multi-threaded C++17 audits totaling ~6.88e8 samples/classes/words verify exact N_k(a) extrema for k = 0..17 (0.421875 <= N_k(a)/(4/3)^k <= 1.898438) and halt direct transfer to sparse low-ratio blocks (6/188, 6/156). Unconditional forward Collatz stopping-time odd and full-N density increments are 0, and we do not yet claim a fully explicit numerical pair (c_0, C_0) for C'.

## 本地重编译命令

```bash
cd paper_route_b
tectonic route_b_cprime_explicit.tex
```

## 待办项（明日可选）

- [ ] 如需补上零 `sInf` 的 Tao 式有限亚稳定性推论（Option B），可增量升级为 `v1.1.0`；
- [ ] 在 Zenodo 打开 `aaddbda/collatz-cprime-explicit-lean` 开关并铸造第 5 个 DOI 后回填至 `CITATION.cff`、`README.md` 与 `route_b_cprime_explicit.tex`。
