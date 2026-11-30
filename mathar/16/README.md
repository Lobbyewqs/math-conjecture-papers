# 五行矩形上的条砖铺砌与四砖共点分布

[中文论文](paper.pdf) · [排版源文件](paper.typ) · [实测验证记录](VERIFICATION.txt)

研究固定棋盘上的 `5 × n` 铺砌。每块砖是可旋转的 `1 × 4` 矩形，沿格线放置。`t` 是恰有四块砖在角上相遇的内部格点数。令 `x = z⁴`。Mathar 第 16 号猜想断言零共点数列的普通生成函数为 `−1 + x + 2/(1 − x − 3x² − 3x³ − x⁴)`。原文给出命题及数表。本次文献检索未找到式（40）的直接早期证明，首证优先权仍待独立核实。[原文第 22 页](https://arxiv.org/pdf/1311.6135#page=22) · [原文表 34](https://arxiv.org/pdf/1311.6135#page=24)

## 证明的范围

- `StaggeredBars.equation40` 证明上述有理式的唯一形式展开逐项等于满足砖块接边条件、没有四砖共点的铺法数，对所有自然数 `n` 成立。`raw_spec` 和 `raw_nodup` 刻画所数的几何对象。
- `StaggeredBars.joint_unique` 对所有自然数 `n,t` 给出论文定理 2 的完整双变量生成函数。`weighted_spec` 和 `weighted_nodup` 证明所计对象覆盖所有指定共点数的铺法，每幅铺法只出现一次。`exact_weights` 对照每个单位列的实际砖角核实 37 个状态的带权转移。`joint_zero` 证明其 `t=0` 系数等于原猜想的几何计数。
- 分块组合证明见论文第 2–3 节。形式证明由截面匹配、有限多项式恒等式及对宽度的归纳得出，允许检查者独立于分块思路复核结论。

## 复现

工程锁定 Lean 4.19.0，只使用随工具链提供的 `Init` 和 `Std`。在解压后的工程目录运行下列命令。Lake 的构建选项已设置 `--trust=0` 和 `-DwarningAsError=true`。[Lean 4.19.0 官方发行版](https://github.com/leanprover/lean4/releases/tag/v4.19.0)

```sh
lake build
lake env lean --trust=0 -DwarningAsError=true Audit.lean
lake env lean --trust=0 -DwarningAsError=true --run Replay.lean
python check_rectangles.py
```

`Audit.lean` 打印主要定理及公理依赖。`Replay.lean` 将全部工程声明交给 Lean 内核，从仅导入 `Init` 与 `Std` 的环境重新检查，并拒绝任何新增逻辑公理。`check_rectangles.py` 只用 Python 标准库，在每个棋盘的第一个空格直接尝试摆砖，独立统计全部砖角的共点分布，另行对照原文表 34。

## 源码索引

| 文件 | 数学内容 |
| --- | --- |
| `StaggeredBars/Geometry.lean`、`Registry.lean` | 任意高度和为五的截面列、边界匹配、共点、完整性与无重复性 |
| `StaggeredBars/Transfer.lean`、`Conjecture.lean` | 几何列与无共点状态的对应、原式（40）的唯一展开 |
| `StaggeredBars/Bivariate.lean` | 双变量整数多项式的归并、移位及柯西乘积 |
| `StaggeredBars/Weights.lean`、`JointFormula.lean` | 真实共点数的带权转移、双变量公式与唯一性 |

排版源文件使用 Typst 0.15.2；构建 Lean 工程与运行枚举无需排版软件。
