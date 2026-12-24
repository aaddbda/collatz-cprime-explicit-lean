# 路线 B 交接文档：融合 `singletaps` 剪枝逆树碰撞界与 `collatz-support-841` 显式逆树框架

> **文档目的**：供后续研究 Agent 直接接手执行。本路线旨在跳出 `Global29–100` 的 188 层纯傅里叶算力泥潭，利用 2026 年 12 月 21 日刚通过完整 CI + Lean 回放的 `singletaps/collatz-inverse-tree-growth` 碰撞界工具，结合我方已有的 `collatz-support-841` 与 `CollatzLab` 显式逆树资产，冲击**显式可算的新逆树常数或更强的固定钟余类支撑指数**。
> **撰写时间**：2026-12-24
> **上游锚点**：[`singletaps/collatz-inverse-tree-growth`](https://github.com/singletaps/collatz-inverse-tree-growth)（固定提交 `abebb367e66a9bc160b644778bf053689e194212`）

---

## 一、核心资产与互补格局

### 1.1 上游刚验证的新工具（`singletaps`, commit `abebb36`）
- **主定理**（`cprime/CPrimeStatement.lean` 的 `conjecture_C_prime_expanded`）：
  令快捷映射 $T(x) = x/2$（偶）或 $(3x+1)/2$（奇），$N_k(a) = \#\{x \in \mathbb{Z} : T^k(x) = a,\ 3 \nmid x\}$。存在同一对实数 $0 < c < C$，对**所有** $k \ge 0$ 与 $3 \nmid a$ 有：
  $$c (4/3)^k < N_k(a) < C (4/3)^k,$$
  且对所有 $k > 0$ 有严格极值分离 $N^-(k) < N^+(k)$。
- **核心武器**（`cprime/CollisionTheorem.lean` + `cprime/GroupRecovery.lean` + `cprime/ProofGuide.md`）：
  1. 把相邻两段拼接后的一次碰撞写为**后段分布与其随机平移的内积**（前段差商提供平移）；
  2. 利用分子范围与字母单射性得到平移的两种最大原子估计，结合有限 Gibbs 耦合与平移刚性得到整行窗口熵控制；
  3. 按三进长度分组控截断和，再用递增截断总增量排除正的逐行余量（`no_rate`）；
  4. `RawDom.lean` / `RawStrips.lean` / `RawBound.lean` 允许在看完整表后按后缀纤维选最大权重代表，只需对整段连续普通行付**一次**碰撞常数 $K_B$。
- **核验强度**：GitHub CI 全通过（290 个源模块、927 份声明、独立回放与标准公理审计）。
- **上游的 3 个明显短板（正是我们的切入机会！）**：
  1. **完全非显式**：`CollisionTheorem.lean` 使用非构造下确界 `sInf (Rates B τ)`（`pace_inf` / `near_inf`），没有给出任何可计算的数值 $c, C$；
  2. **参数门槛极高**：`RawSettings.lean` 取宽 $2^{60}$、指数 $48$；`ProofGuide.md` 中常规段要求成功比例 $\ge 1/8$（依赖 $3^{29} < 4^{23}$ 带来的严格熵余量），无法直接套用到 `6/188`、`6/156` 等低比例有限傅里叶段；
  3. **未接正整数自然密度去重**：`C'` 统计的是 $\mathbb{Z}$ 上允许跨层重访的分支计数，尚未桥接到 Krasikov–Lagarias $x^\gamma$ 或 `collatz-support-841` 固定钟余类支撑。

### 1.2 我方已有可复用资产
- [`aaddbda/collatz-support-841`](https://github.com/aaddbda/collatz-support-841)：固定步长 $j$、固定总指数 $E$ 下的均匀余类支撑 $q^{0.841}/(2^{49}D)$（2,480,058 条 Lean 4 整数不等式，完全无条件闭合，正在等待 arXiv 背书）。
- [`aaddbda/collatz-explicit-density-e146`](https://github.com/aaddbda/collatz-explicit-density-e146)：`research/InverseTreeFinite` 提供可计算的有限精度逆树常数 `6000` 和 `0.001`（覆盖未剪枝计数）。
- [`aaddbda/CollatzLab`](https://github.com/aaddbda/CollatzLab)：Krasikov–Lagarias $k=12$ 线性规划（$0.85$ 框架）、Terras/Korec 密度 1 基础、本地 24 核 CPU + AMD RX 7900 XT GPU（`gfx1100`, ROCm HIP）算力环境。

---

## 二、两条并行可攻破子目标（按确定性排序）

### 子目标 B1：显式 $C'$ 常数化（确定性最高，最稳出新定理）
- **目标**：把 `singletaps` 的“存在 $0 < c < C$”升级为**首对可计算的显式正实数 $(c_0, C_0)$**（哪怕最初是 $c_0 = 10^{-1000}, C_0 = 10^{1000}$ 级），或在显式有限深度 $k_0$ 之外给出显式常数。
- **核心切入点**：
  1. 定位 `CollisionTheorem.lean` 中所有依赖 `sInf (Rates B τ)` / 紧致性反证（`near_inf` → `no_rate`）的环节，检查 `strict_rate` 给出的定量常数 `ceiling B * n + 1` 是否能通过**有限深度显式计算 $n$** 变得完全可构造；
  2. 结合 `InverseTreeFinite`（已有 `6000` 与 `0.001`）和 C++/GPU 穷举 $k \le 20$（全部根剩余类 $3^{k+1}$ 内精确极值），核对有限深度到渐近段的接缝常数。
- **为什么值得做**：这是 `C'` 问世几天后最自然、最干净的后续第一篇改进定理，社区竞争小且与 `singletaps` 仓库零冲突（甚至可直接作为下游扩展仓库或 PR 引用）。

### 子目标 B2：固定标记/低成功比例的平移内积碰撞界（学术含金量最高）
- **目标**：把 `CollisionTheorem.lean` + `GroupRecovery.lean` 里“两段拼接 = 后段分布与随机平移的内积”这一核心引理**独立剥离**，测试它能否迁移到：
  1. **`collatz-support-841` 设定**：固定钟长 $j$、固定总指数 $E$、低成功比例（如 6 标记）下的余类碰撞去重。看能否把 $0.841$ 推向 **$0.85+$** 或大幅砍掉分母中的 $2^{49}$ 常数惩罚；
  2. **Krasikov–Lagarias 差分不等式**：检验平移内积二阶矩是否能压低差分算子的碰撞项，给出独立于 `Global96` 188 层递推的显式下界推进。
- **关键风险检查**：`ProofGuide.md` 的常规段成功比例门槛是 $1/8$（因为用了 $3^{29} < 4^{23}$）。在低比例（如 `6/188`、`6/156`）下，先做**数值证伪实验**测真实平移内积的余量符号，**不要**盲目硬写几千行 Lean！

---

## 三、分阶段可执行路线（建议 1 周 MVP）

### Stage 0（第 1 天）：只读源码测绘 + $\ge 10^8$ 数值排雷
1. 浅克隆 `singletaps/collatz-inverse-tree-growth` 到独立只读目录（例如 `/tmp/singletaps_cprime`，**切勿修改 `/home/canary/Documents/Codex/`**），固定校验 commit `abebb367e66a9bc160b644778bf053689e194212`。
2. 画出以下文件的依赖链并逐项标注“构造性 / 非构造性（使用 `sInf` 或紧致反证）”：
   - `cprime/CollisionTheorem.lean`
   - `cprime/CollisionNoRate.lean`
   - `cprime/CollisionChain.lean` / `CollisionPackets.lean` / `CollisionIncrement.lean`
   - `cprime/GroupRecovery.lean`
   - `cprime/RawSettings.lean` / `RawDom.lean` / `RawStrips.lean` / `RawBound.lean`
3. **强制数值实验（`scripts/` 下 C++17 多线程 / ROCm GPU，$\ge 10^8$ 样本）**：
   - 实验 1（服务 B1）：精确计算 $k = 0..16$（或尽可能高）全部根剩余类 $a \bmod 3^{k+1}, 3 \nmid a$ 的 $N_k(a) / (4/3)^k$ 最小值与最大值（已知 $k=10$ 最小 `9`、最大 `32`，以此作为脚本自检！）；
   - 实验 2（服务 B2）：在固定 6 标记、低成功比例段（`6/188`、`6/156` 及 `support-841` 代表参数）上直接计算“后段分布与前段差商平移之内积” $\log\bigl(3^{\sum r_i}\sum_x \mu(x)^2\bigr)$，并与单段基线 $\sum (r_i\log 3 - \log N_i)_+$ 比较——**直接判读逐行余量 $\delta$ 是否 $\le 0$**。

### Stage 1（第 2–4 天）：独立提取“有限群平移内积碰撞引理”
- 不论最终主攻 B1 还是 B2，先把最纯净、可复用的底层工具抽进 `CollatzLab/`：
  - 定义 $\mathbb{Z}/3^m\mathbb{Z}$ 上的有限概率测度 `mu`、拼接卷积及差商平移内积；
  - 形式化“两段拼接二阶矩 = 随机平移内积”与 `strict_rate` 的**定量显式版本**（把 `C := ceiling B * n + 1` 与局部衰减步长 `n` 全显式化，不用 `sInf`）；
  - 通过 `lake build`（零报错零警告零 `sorry`、`#print axioms` 仅 `[propext, Classical.choice, Quot.sound]`）。

### Stage 2（第 5–7 天）：根据 Stage 0 实测二选一冲刺
- **若实验 2 显示低成功比例段平移内积余量压负**：
  - 主攻 **B2**，将平移内积碰撞界接入 `collatz-support-841` 框架，测算新指数 $\gamma > 0.841$ 或更紧分母常数 $2^c D$（$c < 49$），生成 Lean 4 有限证书并验证闭环。
- **若实验 2 显示低成功比例段余量为正（不可直接迁移）**：
  - **立即果断放弃在低比例段硬套 B2**，全力主攻 **B1**：利用 Stage 0 实验 1 的精确有限深度值 + Stage 1 显式 `strict_rate` 构造，替换 `singletaps` 中的非构造 `sInf` 常数，产出首份显式 $(c_0, C_0)$ 定理（或明确缩小非构造缺口至单个可量化引理）。

---

## 四、验收标准与止损红线

### 验收标准
- 所有新建/修改的 Lean 4 模块必须通过 `lake build`（返回码 0、零警告、零 `sorry`、零 `native_decide`、零自定义 `axiom`），且 `#print axioms` 仅含 `[propext, Classical.choice, Quot.sound]`。
- 实验 1 必须精确复现 `k=10` 已知锚点（最小 `9`、最大 `32`，单位类总计 $2 \cdot 4^k$）；实验 2 样本量 $\ge 10^8$ 奇数/词样本，注意 128 位整数溢出防护。
- 与 `Global1–100` 严格区分：不在逆树分支计数定理里声称推出了正向停时自然密度。

### 止损红线
- **切勿**在 `ProofGuide.md` 的 $1/8$ 成功比例门槛下强行对 `6/188` 调参；Stage 0 实验 2 一旦证伪余量压负，**立刻切回 B1**。
- **切勿**重复发明 `singletaps` 已有的 290 模块全套框架；优先只读复用其定理签名与数学结构，在 `CollatzLab/` 里构建轻量、显式、可计算的独立模块。
- 单模块 `lake build` 连续报错 $\ge 3$ 次时，按项目规则调用 `.venv/bin/python scripts/ask_deepseek.py` 协同排查；单模块最多连续修复 5 轮，超出则回退简化。
