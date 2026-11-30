# Mathar 的四条矩形铺砌猜想

每篇论文独立陈述一条原猜想，给出组合证明、铺法图、计数实例和对应的 Lean 命题。计数固定棋盘坐标，允许矩形砖沿单位格线旋转 90 度。四块不同砖在同一内部格点各贡献一个角时，记为一处四砖共点。

| 原猜想与公式 | 棋盘与砖 | 共点数 | 论文 | Lean 主定理 |
|---|---|---:|---|---|
| 13，式（37） | 4 × n，1 × 4 | 3 | [C13.pdf](papers/C13.pdf) | [StripProofs.conjecture13](StripProofs/C13.lean) |
| 14，式（38） | 4 × n，1 × 4 | 6 | [C14.pdf](papers/C14.pdf) | [StripProofs.conjecture14](StripProofs/C14.lean) |
| 21，式（47） | 6 × n，2 × 3 | 1 | [C21.pdf](papers/C21.pdf) | [StripProofs.conjecture21](StripProofs/C21.lean) |
| 22，式（48） | 6 × n，2 × 3 | 2 | [C22.pdf](papers/C22.pdf) | [StripProofs.conjecture22](StripProofs/C22.lean) |

Richard J. Mathar 于 2013 年将四式明确列为猜想，并在第 5.1 节给出了六行棋盘的条块结构和接缝权重。本文为每个原式给出完整推导及形式证明。此次文献检索未找到直接证明这四个具体公式的更早文献，学术优先权仍待独立核实。[原文第 22 页](https://arxiv.org/pdf/1311.6135#page=22) · [原文第 32 页](https://arxiv.org/pdf/1311.6135#page=32)

## 重跑 Lean 检查

在解压后的工程根目录运行。工具链由 `lean-toolchain` 固定为 `leanprover/lean4:v4.19.0`，只用该版本自带的标准库。可使用 Elan 自动选定版本，也可将该发布版的 `bin` 加入 PATH。[Lean 4.19.0 官方发布](https://github.com/leanprover/lean4/releases/tag/v4.19.0)

```sh
lake build
lake env lean --trust=0 -DwarningAsError=true Audit.lean
lake env lean --trust=0 -DwarningAsError=true --run Replay.lean
```

第一条编译全部模块，工程把警告按错误处理。第二条打印模型与主定理类型及公理依赖。第三条从仅含 Init 和 Std 的环境重新调用内核校验项目中的安全、全定义声明，并确认四条主定理和两条几何枚举定理均存在。四条主定理的传递公理依赖各为 Lean 标准的 `propext` 和 `Quot.sound`。枚举完备性辅助定理 `drawings_spec` 另外使用 `Classical.choice`。工程没有引入新的逻辑公理。归档内的 [VERIFICATION.txt](VERIFICATION.txt) 保存从空构建目录实际运行的输出。

## 机器所证的命题

1. [Geometry.lean](StripProofs/Geometry.lean) 将每一列具体表示为自下而上的砖片，记录每块砖的朝向和相对于其左边界的横向偏移。相邻两列跨缝的砖片在高度、朝向和偏移上必须相配。左右端须闭合。每条接缝上，两侧上下砖角同时出现的高度就是一个共点。实际列序列的枚举长度定义为 `tilingCount`。
2. [Coverage.lean](StripProofs/Coverage.lean) 证明枚举与合法列序列的条件等价，且任意长度、任意目标共点数的枚举均无重复。几何模块中的 `geometric_edges` 和 `count_eq_ways` 将实际几何列计数化为对六个可达状态的计数。后继确定时检验了所有几何允许的候选列。
3. [Certificate.lean](StripProofs/Certificate.lean) 用 `SeriesIdentity` 表达任意长度的等式。设原公式为 F=N/D，则对每个自然数 n，D 与实际铺法数序列的柯西乘积在 n 次的系数等于 N 的 n 次系数。每个分母的常数项为 1。`cauchy_unit_injective` 对次数作强归纳，证明乘以这样的分母是单射。四个名称以 `_unique` 结尾的定理各自证明，满足原有理式的系数序列恰好等于几何铺法数序列。
4. 每个主定理在相应的 C 文件中写出原分子与分母。检查先处理低次数，再验证所有状态和所有允许的剩余共点数上的一个零卷积向量。线性递推和对后续长度的归纳将零向量传至无穷。四个起始次数依次为 10、15、11、16。内核计算使用 `decide`。正文中的组合切割及补充推论在纸面上推导，Lean 从几何计数另证四个原猜想。

## 独立逐砖复算

```sh
python enumerate_check.py
```

该脚本使用 Python 3.9 以上版本的标准库，按列优先寻找第一个空格并尝试摆放一个矩形，在完整铺法中统计每个顶点所属砖角的数目。程序将 n 从 0 到 26 的每个结果分别与四个原有理式的展开比较，并逐项核对原文表 33 或表 49 中列出的每篇八个样本值。

## 编辑论文

四个独立的 Typst 入口均在 `papers`，共用 `style.typ` 生成版式和几何图。排版使用 Typst 0.15.1、Noto Serif SC、Noto Sans SC 与 New Computer Modern Math。下例重建第 13 号论文，其余三篇替换相应编号。

```sh
typst compile papers/C13.typ C13.pdf
```
