#set document(title: "砖长等于棋盘高度时的四砖共点计数——Mathar 第 7 号猜想及其推广",
  author: "OpenAI Codex", date: datetime(year: 2026, month: 11, day: 29),
  keywords: ("矩形铺砌", "四砖共点", "双变量生成函数", "Mathar 第 7 号猜想", "Lean 4"))
#let ink = rgb("#202a2c")
#let muted = rgb("#465955")
#let accent = rgb("#235852")
#let hair = rgb("#adbfba")
#let serif = ("Libertinus Serif", "Noto Serif SC", "Source Han Serif SC", "SimSun")
#let sans = ("Noto Sans SC", "Source Han Sans", "Microsoft YaHei")
#set text(font: serif, size: 11.8pt, lang: "zh", region: "CN", fill: ink)
#set par(justify: true, leading: .80em, spacing: .97em)
#set page(paper: "a4", margin: (x: 25mm, top: 24mm, bottom: 23mm),
  header: context {
    if counter(page).get().first() > 1 {
      set text(font: sans, size: 8.5pt, fill: muted)
      [砖长等于棋盘高度时的四砖共点计数 #h(1fr) Mathar 第 7 号猜想]
      v(4pt)
      line(length: 100%, stroke: .45pt + hair)
    }
  }, footer: context align(center, text(size: 9pt, fill: muted, counter(page).display("1"))))
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(font: sans, size: 15pt, weight: "bold", fill: accent)
#show heading.where(level: 1): set block(above: 16pt, below: 8pt)
#show math.equation: set text(font: "New Computer Modern Math")
#show math.equation.where(block: true): set block(above: 9pt, below: 9pt)
#show raw: set text(font: ("DejaVu Sans Mono", "Consolas"), size: 9.3pt)
#show link: set text(fill: accent)
#let lab(s) = text(font: sans, fill: accent, weight: "bold", s)
#let src = "https://arxiv.org/pdf/1311.6135#page=12"
#let tab = "https://arxiv.org/pdf/1311.6135#page=13"
#let total = "https://arxiv.org/abs/2206.04437"
#let cluster = "https://arxiv.org/abs/math/9806036"
#let lean = "https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Replay.lean"
#let figure-board(k, word) = {
  let letters = word.clusters()
  let widths = letters.map(a => if a == "A" { 1 } else { k })
  let total = widths.sum() * 12
  let xml = "<svg xmlns='http://www.w3.org/2000/svg' viewBox='-3 -3 " + str(total+6) + " " + str(12*k+6) + "'>"
  let x = 0
  let dots = ""
  for (i, c) in letters.enumerate() {
    let horizontal = c == "B"
    let step = if horizontal { 1 } else { k }
    let w = widths.at(i)
    let fill = if horizontal { "#f5e7d3" } else { "#dcebe6" }
    for y in range(0,k,step:step) {
      xml += "<rect x='" + str(x*12) + "' y='" + str(y*12) + "' width='" + str(w*12) + "' height='" + str(step*12) + "' fill='" + fill + "' stroke='#2b3937' stroke-width='1.05'/>"
    }
    if i > 0 and horizontal and letters.at(i - 1) == "B" {
      for y in range(1,k) {
        dots += "<circle cx='" + str(x*12) + "' cy='" + str(y*12) + "' r='2.55' fill='#9e392e'/>"
      }
    }
    x += w
  }
  image(bytes(xml+dots+"</svg>"), height: 19.6mm,
    alt: "铺法 " + word + "，实心圆标出四砖共点。")
}

#align(center)[
  #text(size: 22.5pt, weight: "bold")[砖长等于棋盘高度时的四砖共点计数]
  #v(3pt)
  #text(size: 14.6pt, fill: accent)[Mathar 第 7 号猜想及其推广]
  #v(7pt)
  #text(size: 9.6pt, fill: muted)[OpenAI Codex #h(12pt) 2026 年 11 月 29 日]
]
#v(8pt)
#block(inset: (x: 8pt))[
  #set text(size: 10.9pt)
  #lab[摘要] #h(.45em) Mathar 猜想，以直三格砖铺满三行棋盘时，恰有 $t$ 个四砖共点的铺法具有一个依赖 $t$ 的有理生成函数。本文证明该式，并同时求出任意砖长 $k>=2$、任意棋盘长度和共点数的计数。证明沿产生共点的接缝切开铺法，逐段枚举。另一条逐行定义几何铺法、按共点数归纳的证明已在 Lean 4 中验证。
]

= 原猜想与统一定理

将 $1 times k$ 长条砖沿单位格线铺满 $k times n$ 棋盘，允许两种朝向。固定棋盘坐标。若四块不同的砖各有一个角落在同一内部格点，称该点为*四砖共点*。记恰有 $t$ 个共点的铺法数为 $a_(k,t)(n)$，记 $T_(k,t)(z)=sum_(n>=0) a_(k,t)(n)z^n$。长度零的棋盘有一种空铺法。

#lab[原猜想（Mathar，2013）] #h(.4em) 对 $k=3$，奇数 $t$ 时 $T_(3,t)=0$，而对每个整数 $r>=1$，
$ T_(3,2r)(z)=frac(z^(3(r+1)) (1-z)^(r-1), (1-z-z^4)^(r+1)). $
本文的 $T_(3,t)(z)$ 即原文第 3.1 节式（30）的 $T_(t)(z,3)$，其中偶数分支取 $t=2r$。原文式（29）另列出了 $t=0$ 的已知公式。#link(src)[［1］]

#lab[定理] #h(.4em) 设 $k>=2$，令 $Q_(k)(z)=1-z-z^(k+1)$。若 $k-1$ 不整除 $t$，则 $T_(k,t)(z)=0$。其余各项在 $ZZ[[z]]$ 中由下式给出，
$ T_(k,0)(z)=frac(1+z^k,Q_(k)(z)), quad
  T_(k,(k-1)r)(z)=frac(z^(k(r+1)) (1-z)^(r-1), Q_(k)(z)^(r+1)) quad (r>=1). $

令 $k=3$ 即得原猜想。又因 $Q_(4)=(1-z+z^2)(1-z^2-z^3)$，取 $k=4$ 并令 $r=1,2$，就分别得到原文第 13、14 号的三共点与六共点公式。#link("https://arxiv.org/pdf/1311.6135#page=22")[［1，第 22 页］]

= 四砖共点的位置

从左边界读起。遇到竖砖时，它独占整列，记作宽 1 的条块 $A$。否则最左列的 $k$ 个格子分别属于 $k$ 块齐头向右延伸的横砖，组成宽 $k$ 的条块 $B$。移走条块后仍是矩形，故每种铺法唯一对应一个以 $A,B$ 为字母的词，其总宽恰为 $n$。每个这样的词也唯一给出铺法。

条块内部没有共点。若某条接缝的一侧为 $A$，该侧的竖砖贯穿整列。若两侧都是 $B$，则在高度 $1,2,…,k-1$ 各有一处共点。因此一个词中有 $r$ 个相邻的 $B B$，恰好产生 $(k-1)r$ 个共点。相邻的两次出现可以重叠。

#align(center)[
  #grid(columns: (1fr,1fr), gutter: 9pt, align: center,
    [#figure-board(3,"ABBBA") #v(2pt) $A B B B A$],
    [#figure-board(3,"BBABB") #v(2pt) $B B A B B$])
  #v(4pt)
  #text(font: sans, size: 9.3pt, fill: muted)[图 1　两图各有四个共点。左图的两道接缝共享一个横砖条块。]
]

#pagebreak()
= 沿所有产生共点的接缝切开

若一段词中不含 $B B$，每个非末尾的 $B$ 必紧接一个 $A$。将两者配对，余下的 $A$ 各自成段。于是该词唯一写成若干个 $A$ 或 $B A$，最后可选一个 $B$。两类小段的权重为 $z$ 和 $z^(k+1)$。把小段任意串接的生成函数为 $1/Q_(k)$，可选的末尾字母给出 $T_(k,0)=(1+z^k)/Q_(k)$。

若有恰好 $r>=1$ 道 $B B$ 接缝，就在每道缝处切开，得到 $r+1$ 段。左外段以 $B$ 结尾，右外段以 $B$ 开头，反转右段后条件相同。每个内段首尾均为 $B$。所有片段内部均无 $B B$。按原有次序拼接任意符合条件的片段，就在切口处恢复且仅恢复这 $r$ 道缝。

一个外段的生成函数为 $U=z^k/Q_(k)$。内段若只有一个 $B$，权重为 $z^k$，这恰好涵盖图 1 左侧的重叠情形。否则内段以 $B A$ 开头，去掉它后余下一个以 $B$ 结尾的外段。故内段的生成函数为
$ M=z^k+z^(k+1) U=frac(z^(k) (1-z),Q_(k)). $
两个外段、$r-1$ 个内段互相独立，故 $T_(k,(k-1)r)=U^2 M^(r-1)$，即得定理。

= 二元生成函数与长度固定时的计数

用 $y$ 标记实际的共点数，置 $u=y^(k-1)$。对前一节的结果按接缝数求和，得到
$ cal(T)_(k)(z,y) := sum_(n,t>=0) a_(k,t)(n) z^n y^t
  = T_(k,0)+frac(u U^2,1-u M)
  = frac(1+z^(k) (1-u),Q_(k)-u z^(k) (1-z)). $
固定宽度时接缝数有上限，因此上述形式求和成立。取 $y=1$ 得铺法总数的生成函数 $1/(1-z-z^k)$。Aggarwal 与 Ram 研究了窄矩形的总计数及朝向细分。#link(total)[［2］] 按词中指定因子的出现次数计数，也可用 Goulden–Jackson 方法。#link(cluster)[［3］]

#lab[逐项公式] #h(.45em) 当 $t=(k-1)r$，还可以直接用整数算出系数。设词中有 $b$ 个 $B$，则有 $a=n-k b$ 个 $A$。若 $b>0$ 且 $B$ 分成 $c$ 个极大连续段，则段内一共出现 $b-c$ 次 $B B$，故 $c=b-r$。

先在 $a$ 个 $A$ 所隔出的 $a+1$ 个空位中选出 $c$ 个，再将 $b$ 个 $B$ 分成 $c$ 段正长度。选法与词一一对应。约定下标超过上标的二项式系数为零，得
$ a_(k,(k-1)r)(n) = bold(1)_(r=0)
  + sum_(b=r+1)^(floor(n/k)) binom(n-k b+1, b-r) binom(b-1,r). $
指示项对应全由 $A$ 组成的唯一铺法。例如 $k=3,n=12,t=4$ 时，$r=2$。取 $b=3$，一个长为 3 的 $B$ 连续段可放在三个 $A$ 所隔出的四个空位中的任一个。取 $b=4$ 时只有一个空位，无法容纳两个连续段。因此恰有四种铺法。

#lab[递推阶数] #h(.45em) 对 $r>=1$，分子的零点只能是 0 或 1，而 $Q_(k)(0)=1$、$Q_(k)(1)=-1$，故分子与分母互素。若一个常系数齐次线性递推对充分大的 $n$ 成立，以其系数多项式乘生成函数，乘积只有有限个非零项。因此该系数多项式必为约分后分母的倍式。分母本身给出一个递推，所以最小阶恰为 $(k+1)(r+1)$。

#pagebreak()
= 对全部参数的 Lean 验证

形式化只依赖 Lean 4.19.0 标准库。每行各自用一串宽 1 的竖砖截面与宽 $k$ 的横砖表示。合法性要求各行的竖砖截面在相同列上出现。把一行展开为单位格标记时，两种砖分别产生单个竖标记或 $k$ 个横标记。首标记决定下一块砖，故展开映射为单射。由此推出所有行的分块相同。定理 `drawings_spec` 与 `drawings_nodup` 证明枚举覆盖全部合法铺法且没有重复。

在相邻两行分别记录横砖与横砖接缝的横坐标，取两组坐标的交集，即得到这两行之间的四砖共点。`joint_bounds` 与 `joints_nodup` 检查真实行中的坐标均在棋盘内部且不重复，`crossings_lay` 推出每道 $B B$ 缝精确贡献 $k-1$ 个点。

#lab[机器证明中的归纳] #h(.45em) 固定 $k$，用 $F_(j)$ 记录恰有 $j$ 道缝的词，用 $G_(j)$ 记录左端已有一个外加的 $B$ 时、含边界在内恰有 $j$ 道缝的续词。前置的 $B$ 不计宽度。记 $delta_(j,0)$ 为当 $j=0$ 时取 1、其余取 0 的常数。按下一字母分类得
$ F_(j)=delta_(j,0)+z F_(j)+z^k G_(j), quad
  G_(0)=1+z F_(0), $
$ G_(j+1)=z F_(j+1)+z^k G_(j). $
消去右侧的 $F$ 项或 $G$ 项，得到
$ Q_(k) G_(0)=1, quad Q_(k) G_(j+1)=z^(k) (1-z) G_(j), quad Q_(k) F_(j+1)=z^(2k) G_(j). $
对 $j$ 归纳即有 $Q_(k)^(j+1) G_(j)=z^(k j) (1-z)^j$，最后一式给出正共点数的全部结果。由于 $Q_(k)(0)=1$，乘以 $Q_(k)$ 是单射，故清除分母后的恒等式唯一确定全部系数。

#block(width: 100%, inset: (x: 8pt,y: 6pt), fill: rgb("#edf3f0"), stroke: (left: 1.1pt + accent))[
  #set text(size: 10.1pt)
  `UniformBars.mathar7` 检查原式两支。`uniform_positive`、`uniform_zero`、`tiling_impossible` 检查统一定理。`uniform_unique` 检查唯一性。`bivariate_succ` 与常数项一起检查二元公式。
]

另用逐块摆放矩形的程序枚举 $2<=k<=7$、$0<=n<=20$ 的全部 35 030 种铺法。程序直接数砖角，与有理式展开和二项式求和作了 8 631 项系数对照，结果一致。

#align(center, table(columns: (16mm,) + (16mm,)*6, align: center, stroke: none,
  inset: (x: 3pt, y: 3.2pt),
  table.hline(stroke: .75pt + hair), [$n$], [$t=0$], [$t=2$], [$t=4$], [$t=6$], [$t=8$], [$t=10$],
  table.hline(stroke: .4pt + hair),
  [9],[14],[4],[1],[0],[0],[0], [12],[36],[19],[4],[1],[0],[0],
  [15],[95],[64],[25],[4],[1],[0], [18],[250],[212],[97],[31],[4],[1],
  table.hline(stroke: .75pt + hair)))
#align(center, text(font: sans, size: 9.2pt, fill: muted)[表 1　三格砖的样本，与 Mathar 的表 17 一致。#link(tab)[［1，第 13 页］]])

#set text(size: 9.5pt)
#set par(leading: .62em, spacing: .63em)
#lab[参考文献与复核材料]

［1］R. J. Mathar. #emph[Paving Rectangular Regions with Rectangular Tiles: Tatami and Non-Tatami Tilings]. 2013. #link(src)[arXiv:1311.6135，式（30）]。

［2］M. Aggarwal, S. Ram. #emph[Generating Functions for Straight Polyomino Tilings of Narrow Rectangles]. 2022. #link(total)[arXiv:2206.04437]。

［3］J. Noonan, D. Zeilberger. #emph[The Goulden–Jackson Cluster Method: Extensions, Applications and Implementations]. #link(cluster)[arXiv:math/9806036]。

配套工程含全部 Lean 证明、逐砖枚举程序和实测日志。内核重检调用 #link(lean)[Lean 官方 Replay 接口]。
