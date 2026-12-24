# 路线 B 审校意见与下一轮推进建议（Rounds 45–47）

**审校对象**：[route_b_review_bundle_2026-12-24.zip](file:///home/canary/antigravity/route_b_review_bundle_2026-12-24.zip)（`99,977` B，`sha256:915b835355d959ea8ec57d7bb5932f7c8ebdddbbb498d522fcd6d1715112cc7f`）  
**审校日期**：2026-12-24  
**上游锚点**：`singletaps/collatz-inverse-tree-growth`（固定提交 `abebb367e66a9bc160b644778bf053689e194212`）  
**总体裁定**：**基础非常扎实、止损纪律极佳，但目前暂不建议直接发 `v1.0.0`**——发现 **1 个 P0 打包 Bug**（随包 `verify_route_b_axioms.lean` 无法直接运行）、**1 个 P1 结构未接线缺口**（`ExplicitRigid` 与 `ExplicitNoRate` 尚未桥接），以及 **1 个 P1 证明挖掘表述需收紧**（`open_induction_rate_barrier` 的适用边界）。只需 **1–2 轮**即可打磨成非常漂亮的独立发布仓库 + 论文 + Zenodo DOI。

---

## 一、独立复核已通过项

| 核验项 | 独立复核结果 |
|---|---|
| **清单与工作区一致性** | `SHA256SUMS.txt` **22 / 22 OK**；4 个 Lean 4 模块与本地 [CollatzLab/](file:///home/canary/antigravity/CollatzLab) 逐字节一致 |
| **独立 `lake build`** | `CollatzLab.{InverseTreeCollision,ExplicitRigid,ExplicitPhaseGap,ExplicitNoRate}` 独立构建 **`6,649 jobs`、0 error / 0 warning** |
| **去注释卫生与行宽扫描** | 4 模块共 `4,076` 行，最大行宽 `100`；**0 `sorry` / 0 `admit` / 0 `axiom` / 0 `native_decide` / 0 `unsafe` / 0 `implemented_by`** |
| **全量 `#print axioms`（修复顶层 import 后）** | **204 / 204 条声明**通过：**3 条零公理**，其余 **201 条严格为 `[propext, Classical.choice, Quot.sound]` 子集** |
| **B2 止损实验纪律** | `route_b_collision_probe.cpp`（`10^8` 真实奇数轨迹 + 至 `(188, 6)` 共 `5.657×10^10` 词精确 DP + 稀疏对抗子集，`max_dp_err=5.13e-13`，`overflow=0`）干脆证伪低比例 `6/188`、`6/156` 直接迁移，严格按红线切回 B1 |
| **B1 有限深度精确锚点** | `route_b_cprime_exact.cpp`（`k=0..17`，`387,420,488` 单位类，`0.354s`）精确命中 `k=10` 锚点（`N_min=9, N_max=32, sum=2·4^10`），给出 `min c_k = 0.421875`（`k=3`）、`max C_k = 1.898438`（`k=4, 5`） |
| **两颗独立强定理** | `ExplicitRigid.lean`（Pinsker + Fannes–Audenaert + `explicit_rigid` / `explicit_uniform_rigid`，替代 `IsCompact.exists_isMinOn`）与 `ExplicitPhaseGap.lean`（`wordCode_swap` + `bezout_pow2_pow3_bounded` + `explicit_phase_gap` 显式界 `exp(-1/(4·162^d))`，替代 `IsCompact.exists_isMaxOn`）推导严密、零跳跃 |

---

## 二、发现的 4 个具体问题（按优先级排序）

### 1. [P0] `lean/verify_route_b_axioms.lean` 随包无法直接运行，且缺少 `lake-manifest.json`

- **实测报错**：直接运行 `lake env lean lean/verify_route_b_axioms.lean` 在第 68 行直接失败：
  ```text
  error: invalid 'import' command, it must be used in the beginning of the file
  ```
- **原因**：该脚本是将 4 个单模块的校验片段直接拼接而成，导致后 3 个 `import` 命令出现在文件中部（我方复核时将 4 条 `import` 提到文件头部后，`204/204` 全部通过）。
- **同时注意**：独立子包 `lean/` 目录下缺少 `lake-manifest.json`，外部审稿人在干净环境中无法仅靠 `lean/` 锁定精确的 Mathlib `v4.36.0` 依赖提交。
- **修复建议**：将全部 4 条 `import` 统一置于文件开头，补齐 `lean/lake-manifest.json`，并在 CI/打包前实测一次 `lake env lean verify_route_b_axioms.lean` 退出码为 `0`。

### 2. [P1] `ExplicitRigid` 与 `ExplicitNoRate` 尚未真正接线（目前仍是两座孤岛）

- **代码事实**：`ExplicitNoRate.lean` 第 9 行写了 `public import CollatzLab.ExplicitRigid`，但全文 **0 次引用** `ExplicitRigid`、`rigidConst`、`uniformRigidConst`、`explicit_rigid` 或 `explicit_uniform_rigid`。
- **实际影响**：`no_near_maximizer_of_ge_noRateThreshold`、`explicit_rate_drop_of_pace_modulus` 与 `collision_bound_via_single_sInf` 目前都把 `NoiseRegime`（即 `D_fn`）当作**外部抽象假设参数**传入——也就是说，从 `singletaps` `CollisionUniform.lean`（`Pace` + `uniform_rigid` → `regime`）到 `NoiseRegime` 的中间桥梁还没有形式化。
- **修复建议**：新增 **`CollatzLab/ExplicitUniform.lean`**，移植并显式化 `CollisionUniform.lean`，真正调用 `ExplicitRigid.explicit_uniform_rigid` 由 `Covers`（`Pace`）推导出带闭式 `D_fn` 的 `NoiseRegime B m a α D`，从而消去 `collision_bound_via_single_sInf` 中的 `hnoise` 假设参数。接通这一层后，才能实至名归地宣称 **“整个 `CollisionTheorem` 流水线仅剩唯一一处 `sInf Rates`”**。

### 3. [P1] `open_induction_rate_barrier`（`ExplicitNoRate.lean:1229–1270`）的数学表述必须收紧

- **先肯定**：该负对照模型 `barrierF δ := if δ ≤ 1/2 then ⊤ else 2 / (δ - 1/2)` 本身完全正确——它严格证明了单凭**单点一步下降规则**
  $$f(\delta + \Phi(C)) \le C \implies f(\delta) \le 2C + 1 \qquad \bigl(\Phi(C) \le \tfrac{1}{C+2}\bigr)$$
  无法排除在 $\delta = 1/2$ 处发散，从而直接否定了“把 `explicit_rate_drop_of_pace_modulus` 当作常数 `K_mod` 从 $\delta = 1$ 朴素迭代出闭式 $C(B, \varepsilon)$”的捷径。
- **必须补上的严谨限定（避免被数理逻辑/证明挖掘审稿人质疑）**：
  `barrierF` **并不满足** `collision_bound_via_single_sInf` 实际使用的**全模数规则**：
  $$\forall \eta > 0,\ f(\delta + \eta) \le K_{\mathrm{mod}}(\eta) \implies f\bigl(\delta - 1/N(K_{\mathrm{mod}})\bigr) \le M(K_{\mathrm{mod}}).$$
  因为在 $\delta = 1/2$ 处，`barrierF` 对每个 $\eta > 0$ 确实都有限（取 $K_{\mathrm{mod}}(\eta) = 2/\eta$），按全模数规则立刻就与 $f(1/2) = \top$ 矛盾了！
- **建议改写**：在文档、代码注释及未来论文中精确表述为：
  - `open_induction_rate_barrier` 否定了**朴素单点一步迭代**提取闭式常数；
  - 若要直接从**全模数** `sInf` 开归纳中提取显式界，需要的是**高阶 bar recursion / Tao 式有限亚稳定性（metastability）**（或在 `D_fn` / `K_mod` 上证明不依赖历史 `K_mod` 的一致率下降）。

### 4. [P2] 统计口径与常数现实性说明

1. **定理计数口径**：`REVIEW_README.md` 写 `204` 条公开定理，而正则 `^(theorem|lemma)` 只匹配到 `176` 条（差额 `28` 条为带 `@[simp]` 前缀的声明）。后续写 CI 校验脚本时建议使用多行解析 `#print axioms` 输出（与我方核验一致），避免行数误判。
2. **显式常数的量级披露**：`singletaps` 上游 `RawSettings.lean` 取 $d = 2^{60}, k = 48$，代入 `explicitPhaseGapConst d = 1 / (4 · 162^d)` 后，该常数虽然 100% 显式可算、但数值上极其微小。文档与论文应诚实区分“**理论显式可计算（explicitly computable / primitive-recursive）**”与“**人类可读的紧数值界（like `c₀ = 0.42, C₀ = 1.90`）**”。

---

## 三、下一步可执行方案（建议 1–2 轮即具备发仓 + 论文条件）

### Round B4（必做：修复 + 真正接线）

1. **修打包与 CI**：修复 `lean/verify_route_b_axioms.lean`（4 条 `import` 全部置顶），补齐 `lean/lake-manifest.json`，确认干净目录可一键复核。
2. **打通唯一未接桥梁**：新增 **`CollatzLab/ExplicitUniform.lean`**，用 `ExplicitRigid.explicit_uniform_rigid` 真正证出 `Covers (Pace) → NoiseRegime`（给出闭式 `D_fn`），让 `ExplicitNoRate.lean` 真正消费 `ExplicitRigid` 并消去 `collision_bound_via_single_sInf` 的 `hnoise` 假设。
3. **收紧表述**：按第二节第 3 条修正 `open_induction_rate_barrier` 的文档注释与 `REVIEW_README.md`。

### Round B5（二选一，推荐选项 1）

- **选项 1（强烈推荐 — 高 ROI 独立发表）**：
  - 顺手补充一个极干净的 **Tao 式有限亚稳定性推论**（~80 行 Lean 4，**完全不含 `sInf`**，直接从 `explicit_rate_drop_of_pace_modulus` + `ExplicitUniform` 导出对任意快速增长函数 `F : ℕ → ℕ` 的有限稳定区间，说明证明挖掘角度的完整构造性收获！）；
  - 起草 8–10 页单文件 LaTeX 论文（定位：`math.NT` + `cs.LO`，主题 *Quantitative Constructivization of Pruned Inverse-Tree Collision Bounds and Barriers in Lean 4*），新建独立公开仓库（如 `collatz-cprime-explicit-lean`）并铸造 Zenodo DOI；
  - 完成后可顺手向上游 `singletaps/collatz-inverse-tree-growth` 提一个轻量 Issue / PR 引用你的 `ExplicitRigid` 与 `ExplicitPhaseGap` 独立成果（两项去紧致化定理本身就很有参考价值）。
- **选项 2（进阶延伸，视精力决定）**：
  - 审计 `GroupRecovery.lean` / `OneInput.lean`（`menu_exists`、`pad_exists`、`high_sections_threshold`），核查下游包装层是否还藏有**第二处**独立于 `CollisionTheorem` 的非构造/紧致性步骤，形成完整的全局依赖地图。

---

## 四、验收门槛

- `lake build` 返回码 `0`，零报错、零警告、零 `sorry`、零 `native_decide`。
- 修复后的 `lake env lean verify_route_b_axioms.lean` 直接返回码 `0`，全部公开声明严格仅依赖 `[propext, Classical.choice, Quot.sound]` 子集。
- `ExplicitUniform.lean` 实证接线（`grep` 确认 `ExplicitNoRate` 或新汇总模块真正调用 `explicit_uniform_rigid`），无悬空未接线 `import`。
- 明确标注：无条件正向停时奇数密度与全 $\mathbb{N}$ 密度增量均为 `0`；未修改 `/home/canary/Documents/Codex/` 下任何文件。
