# Mathar 第 7 号猜想与任意砖长的推广

[独立中文论文](paper.pdf) · [Typst 源码](paper.typ) · [编译、内核重检与枚举日志](VERIFICATION.txt)

研究用允许旋转的 1 × k 砖铺满 k × n 棋盘的铺法。棋盘坐标固定，砖沿单位格线放置。设 T(k,t) 为恰有 t 个四砖共点的普通生成函数，变量 z 记录棋盘长度。令 Q = 1 − z − z^(k+1)。对每个 k ≥ 2，结果为

- 当 k−1 不整除 t 时，T(k,t) = 0。
- 当 t = 0 时，T(k,0) = (1+z^k)/Q。
- 当 t = (k−1)r 且 r ≥ 1 时，T(k,t) = z^{k(r+1)} (1−z)^{r−1}/Q^{r+1}。

k = 3 的奇数分支与正偶数分支正是 Mathar 2013 年预印本的第 7 号猜想。原文另将零共点的情形列作定理 13。原作者公开给出了猜想和数据。在本次检索所及的资料中，未找到直接证明式（30）全部参数的更早文献。一般的词模式计数方法早已存在，本文不主张已确认的首证优先权。[Mathar 原文第 12 页](https://arxiv.org/pdf/1311.6135#page=12) · [Noonan 与 Zeilberger 的通用词枚举方法](https://arxiv.org/abs/math/9806036)

## 重跑形式证明

在解压后的工程根目录运行以下命令。工具链锁定为 `leanprover/lean4:v4.19.0`，只依赖该版本自带的标准库。可让 Elan 读取 `lean-toolchain`，也可直接使用该版本的 `bin` 目录。[Lean 4.19.0 官方发行版](https://github.com/leanprover/lean4/releases/tag/v4.19.0)

```sh
lake build
lake env lean --trust=0 -DwarningAsError=true Audit.lean
lake env lean --trust=0 -DwarningAsError=true --run Replay.lean
```

第一条命令编译四个证明模块及总入口。第二条报告实际定理类型和公理依赖。第三条从仅包含 Init 和 Std 的新环境重新调用 Lean 内核检查工程声明，并核实主要定理已进入重建后的环境。原猜想与统一公式使用 Lean 标准的 `propext`、`Classical.choice` 和 `Quot.sound`。工程没有新增逻辑公理，也没有使用证明占位符。

## 定理入口

所有名称均在 `UniformBars` 命名空间内。

| 模块 | 定理 | 含义 |
|---|---|---|
| [Geometry.lean](UniformBars/Geometry.lean) | `aligned`、`drawings_spec`、`drawings_nodup` | 各行的竖砖标记必须对齐。所有合法几何铺法恰好各枚举一次。 |
| [Geometry.lean](UniformBars/Geometry.lean) | `joint_bounds`、`joints_nodup`、`crossings_lay` | 相邻横砖接缝的横坐标位于内部且不重复。相邻行的接缝交集计数给出每道横砖条块接缝的 k−1 个几何共点。 |
| [Series.lean](UniformBars/Series.lean) | `den_power_injective` | 任意次乘以 Q 的作用都保持系数序列的可区分性。 |
| [Counting.lean](UniformBars/Counting.lean) | `state_eq`、`tiling_seams`、`tiling_impossible` | 从逐词计数推导状态递推，建立接缝数与实际共点数的精确关系。 |
| [Theorem.lean](UniformBars/Theorem.lean) | `mathar7` | 原式对任意自然数 t 的奇数和正偶数两个分支。 |
| 同上 | `uniform_zero`、`uniform_positive`、`uniform_unique` | 任意砖长的零共点与正共点公式，以及正共点公式的唯一性。 |
| 同上 | `bivariate_succ` | 与零次项合用，给出二元有理式对每个接缝变量次数的系数恒等式。 |

形式幂级数直接表示为函数 `Nat → Int`，等式表示每个次数的系数相等。`shift s`、`diff`、`den k` 依次表示乘以 z^s、1−z、Q。`iterate (den k) j` 表示乘以 Q^j。`uniform_positive` 的形参是论文中的正接缝数减一，故代码中的 `r+2` 对应论文分母的指数。

论文第 4 节的二项式逐项公式和最小递推阶数另外给出纸面证明。逐项公式还参加下面的独立枚举对照。

## 独立逐砖核对

```sh
python check_rectangles.py
```

脚本只用 Python 3.9 以上版本的标准库，直接在单位格上放置矩形砖，逐个顶点数砖角。对 k 从 2 到 7、n 从 0 到 20 的全部棋盘，它核对清除分母得到的系数、二项式和及实际摆砖数，并与原文表 17 的四行数据对照。每个 k 都检查 t 从 0 到 (k−1)×19+1，包含所有可能的内部格点数和至少一个超界值。[原文表 17](https://arxiv.org/pdf/1311.6135#page=13)

## 重建论文

```sh
typst compile paper.typ paper-rebuilt.pdf
```

交付的 PDF 使用 Typst 0.15.1 和本地 Noto Serif SC、Noto Sans SC、New Computer Modern Math 字体。两幅铺法示意由源码按实际砖角坐标绘制。
