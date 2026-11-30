# 数学猜想论文集

本仓库收录 8 篇中文论文。前七篇讨论 Richard J. Mathar 在矩形铺砌中提出的生成函数猜想，第八篇是 Levent Alpöge 黎曼猜想证明的中文精简讲义。每篇提供可单独阅读的 PDF，署名和参考文献见各篇首页与正文。

## 论文目录

| 主题 | 中文论文 | 页数 | 证明和复核材料 |
| --- | --- | ---: | --- |
| Mathar 第 7 号 | [砖长等于棋盘高度时的四砖共点计数](mathar/07/paper.pdf) | 3 | [Lean 工程与复现说明](mathar/07/README.md) |
| Mathar 第 13 号 | [长条砖铺砌中的三个四砖共点](mathar/13-14-21-22/papers/C13.pdf) | 2 | [Lean 定理](mathar/13-14-21-22/StripProofs/C13.lean) |
| Mathar 第 14 号 | [长条砖铺砌中的六个四砖共点](mathar/13-14-21-22/papers/C14.pdf) | 2 | [Lean 定理](mathar/13-14-21-22/StripProofs/C14.lean) |
| Mathar 第 16 号 | [五行矩形上的条砖铺砌与四砖共点分布](mathar/16/paper.pdf) | 4 | [Lean 工程与复现说明](mathar/16/README.md) |
| Mathar 第 21 号 | [矩形砖铺砌中的唯一四砖共点](mathar/13-14-21-22/papers/C21.pdf) | 2 | [Lean 定理](mathar/13-14-21-22/StripProofs/C21.lean) |
| Mathar 第 22 号 | [矩形砖铺砌中的两个四砖共点](mathar/13-14-21-22/papers/C22.pdf) | 2 | [Lean 定理](mathar/13-14-21-22/StripProofs/C22.lean) |
| Mathar 第 33 号 | [恰有两处四砖共点的矩形铺砌](mathar/33/paper.pdf) | 3 | [Python 有限枚举](mathar/33/verify_tilings.py) |
| 黎曼猜想 | [从惰性素数的单边估计到黎曼猜想](riemann/paper.pdf) | 12 | [精简稿源文件](riemann/paper.typ) · [Lean 源码与复核材料包](riemann/lean-and-sources.zip) |

## 矩形铺砌

四砖共点指四块不同的砖在棋盘内部同一个格点各贡献一个角。第 21、22 号论文按固定坐标计数，第 33 号把可由棋盘旋转或反射互换的铺法计作同一类。各篇沿用 Mathar 的编号。[Mathar 的原始预印本](https://arxiv.org/abs/1311.6135)

第 7、13、14、16、21、22 号附有 Lean 4.19.0 工程，各工程中的 `README.md` 给出构建和内核复核命令。第 13、14、21、22 号共用铺砌模型，四篇论文各有独立的定理文件。第 33 号的组合证明见 PDF，附带的 Python 程序核对有限宽度的计数。[四篇共用工程的说明](mathar/13-14-21-22/README.md)

## 黎曼猜想讲义

中文讲义依据 Levent Alpöge 与 Claude 合作完成的证明、其可读版 Lean 工程，以及 Michael O. Rubinstein 的英文讲义。文中展开单边估计与排除零点的推导，二次扭曲的零密度估计和三个几何定理链接到原形式化证明。[原作者说明](https://alpo.ge/remark.pdf) · [固定版本的 Lean 工程](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh) · [Rubinstein 英文讲义](https://math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf)

使用 Lean 4.35.0 随附的独立检查器 `con-ron`，本地重放完整证明导出时接受了 216,571 条声明。材料包内保留上游工程的许可证、NOTICE 和署名文件。[本地内核输出](riemann/kernel-check.txt) · [MIT 的独立核验记录与导出数据](https://math.mit.edu/~drew/shortgrh/)
