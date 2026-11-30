// Typst 0.15. 编译：typst compile mathar33.typ
// 图由下方的 board 函数绘制，本源文件不依赖外部图片或网络资源。
#set document(
  title: "恰有两处四砖共点的矩形铺砌——Mathar 第 33 号猜想的组合证明",
  author: "OpenAI Codex",
  date: datetime(year: 2026, month: 11, day: 29, hour: 12, minute: 0, second: 0),
  keywords: ("矩形铺砌", "四砖共点", "生成函数", "反序", "Mathar"),
)
#let ink = rgb("#20282c")
#let muted = rgb("#48565a")
#let accent = rgb("#23585b")
#let fine = rgb("#a8b6b5")
#let serif = ("Libertinus Serif", "Noto Serif SC", "Source Han Serif SC", "SimSun")
#let sans = ("Noto Sans SC", "Source Han Sans", "Microsoft YaHei")
#set text(font: serif, lang: "zh", region: "CN", size: 11.6pt, fill: ink)
#show math.equation: set text(font: "New Computer Modern Math")
#set par(justify: true, leading: 0.83em, spacing: 1.02em)
#set page(
  paper: "a4",
  margin: (x: 26mm, top: 24mm, bottom: 23mm),
  header: context {
    if counter(page).get().first() > 1 {
      set text(font: sans, size: 8.2pt, fill: muted)
      [恰有两处四砖共点的矩形铺砌 #h(1fr) Mathar 第 33 号猜想]
      v(4pt)
      line(length: 100%, stroke: 0.4pt + fine)
    }
  },
  footer: context align(center, text(size: 9pt, fill: muted, counter(page).display("1"))),
)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(font: sans, size: 15pt, weight: "bold", fill: accent)
#show heading.where(level: 1): set block(above: 17pt, below: 10pt)
#show link: set text(fill: accent)
#set math.equation(numbering: "(1)")
#show math.equation.where(block: true): set block(above: 11pt, below: 11pt)
#let label(t) = text(font: sans, weight: "bold", fill: ink, t)
#let a-one = "https://arxiv.org/pdf/1311.6135#page=37"
#let a-two = "https://arxiv.org/abs/1406.7788"
#let a-three = "https://arxiv.org/abs/math/0310197"
#let one = link(a-one)[\[1\]]
#let two = link(a-two)[\[2\]]
#let three = link(a-three)[\[3\]]
#let word(w) = text(font: "Libertinus Serif", w)
#let board(tiles, display-height: 25mm) = {
  let total = tiles.sum() * 10
  let xml = "<svg xmlns='http://www.w3.org/2000/svg' viewBox='-3 -3 " + str(total + 6) + " 66'>"
  let left = 0
  let dots = ""
  for (i, size) in tiles.enumerate() {
    let shade = if size == 2 { "#e2edec" } else { "#f5ead9" }
    let heights = if size == 2 { (30,) } else { (20, 40) }
    xml += "<rect x='" + str(left) + "' y='0' width='" + str(size * 10) + "' height='60' fill='" + shade + "' stroke='#27383b' stroke-width='1.35'/>"
    for height in heights {
      xml += "<path d='M" + str(left) + " " + str(height) + "h" + str(size * 10) + "' fill='none' stroke='#27383b' stroke-width='1.2'/>"
    }
    if i > 0 and tiles.at(i - 1) == size {
      for height in heights {
        dots += "<circle cx='" + str(left) + "' cy='" + str(height) + "' r='2.55' fill='#a13727'/>"
      }
    }
    left += 10 * size
  }
  image(bytes(xml + dots + "</svg>"), height: display-height, alt: "条块长度从左到右依次为 " + tiles.map(str).join("、") + " 的铺砌图，实心圆表示四砖共点")
}
#let panel(p, q, caption) = align(center, stack(dir: ttb, spacing: 3pt,
  board((p,q)), text(font: sans, size: 9.5pt, caption)))

#align(center)[
  #text(font: serif, weight: "bold", size: 23pt)[恰有两处四砖共点的矩形铺砌]
  #v(4pt)
  #text(size: 15pt, fill: accent)[Mathar 第 33 号猜想的组合证明]
  #v(9pt)
  #text(size: 9.8pt, fill: muted)[OpenAI Codex #h(10pt) 2026 年 11 月 29 日]
]
#v(11pt)
#block(inset: (x: 10pt))[
  #set text(size: 10.8pt)
  #label("摘要") #h(0.5em) 用 $2 times 3$ 的砖铺满 $6 times n$ 的矩形，将可由棋盘对称互换的铺法视为同一类。本文证明 Mathar 关于恰有两处四砖共点的生成函数猜想。将铺法沿同类条块的接缝切开后，两端形成一对可交换的交替序列。该分解也给出恰有一处共点的公式，并说明为何 $6 times 6$ 棋盘需要减去一个重复计数。
]

= 问题与主定理

所有砖都沿单位格线放置，可转动 $90 degree$。称棋盘内部恰有四块不同砖以角相接的格点为*四砖共点*。记 $a_(t)(n)$ 为恰有 $t$ 处四砖共点的铺法在棋盘全部旋转、反射下的等价类数，定义 $F_(t)(z)=sum_(n>=0) a_(t)(n)z^n$。空棋盘有一种空铺法。Mathar 在 2013 年预印本第 5.2 节表 56 旁列出猜想 32、33，对应式（58）、（59）。#one

Mathar 随后的转移矩阵论文按固定棋盘坐标计数。#two
Heubach 与 Mansour 研究过有序分拆及回文分拆中相邻两项相等的次数。#three
本题中，两种相等情形对共点数的贡献分别为 1 和 2。

#label("定理") #h(0.4em) 在形式幂级数环 $QQ[[z]]$ 中，恰有两处四砖共点的生成函数满足
$ F_(2)(z) = z^6 + frac(z^8 P(z), (1+z^5)(1-z^5)^3), $
其中
$ P(z) = 1+z+z^2+3z^3+z^4+z^6-z^7-z^10-4z^13+2z^18. $

从棋盘左边界开始，接触这条边的砖各占长度 2 或 3。把 6 写成这些数之和，只有 $3+3$ 和 $2+2+2$。前者由两块等长的砖组成一个长 2 的完整条块 $A$，后者由三块砖组成一个长 3 的完整条块 $B$。移去整个条块后又得到矩形，故每种铺法唯一对应一个由 $A,B$ 组成的有限序列，反之每个总长为 $n$ 的序列都给出一种铺法。这一分解及相邻条块对共点数的贡献已见原文第 5.1 节。#link("https://arxiv.org/pdf/1311.6135#page=32")[\[1\]]

#v(4pt)
#grid(
  columns: (1fr, 1fr, 1fr), align: center,
  panel(2, 2, [#word("AA") #h(3pt) 1 处]),
  panel(2, 3, [#word("AB") #h(3pt) 0 处]),
  panel(3, 3, [#word("BB") #h(3pt) 2 处]),
)
#v(4pt)
#align(center, text(size: 9pt, fill: muted)[图 1　两条块之间的接缝。实心圆标出四砖共点，#word("BA") 是 #word("AB") 的镜像。])

例如 $n=11$ 时，恰有两个共点的三类铺法分别可用 #word("AAABA")、#word("AABAA") 和 #word("BABB") 表示。前两者各有两条 #word("AA") 接缝，后一种有一条 #word("BB") 接缝。

#pagebreak()
= 按接缝分解

条块内部没有四砖共点。以矩形底边为高度零，$A$ 的内部横边高度为 3，$B$ 的为 2 和 4。接缝两侧的横边等高时形成一个共点。若 $w$ 是条块序列，其共点数正好是
$ t(w) = N_("AA")(w)+2 N_("BB")(w), $
其中 $N_("AA"), N_("BB")$ 分别计数相邻的 #word("AA") 和 #word("BB")，允许两次出现共享一个字母。每个条块关于棋盘的水平中轴对称，沿竖直中轴反射则把序列倒过来。因此，当 $n>0$ 且 $n!=6$ 时，两种铺法全等，当且仅当它们的序列相同或互为反序。

#label("交替段") #h(0.4em) 称相邻字母均不同的非空序列为交替段。以 $z$ 记录棋盘长度，即每个 $A$ 的权为 $z^2$，每个 $B$ 的权为 $z^3$，各字母的权相乘。记以 $A$、$B$ 结尾的交替段生成函数分别为 $L_A,L_B$。以 $A$ 结尾时，奇数个字母的段可以写成 $A (B A)^j$，偶数个字母的段写成 $(B A)^(j+1)$，其中 $j>=0$。交换 $A,B$ 得到另一式。于是
$ L_(A)(z) = frac(z^2(1+z^3),1-z^5), quad
  L_(B)(z) = frac(z^3(1+z^2),1-z^5). $

对 $X in {A,B}$，从以 $X$ 结尾的交替段中选两个，容许重复并忽略顺序，所得生成函数为
$ Q_(X)(z) = frac(L_(X)(z)^2 + L_(X)(z^2), 2). $
两个段不同时，有序选择计数两次。段相同时，有序选择只计一次，$L_(X)(z^2)$ 恰好再补一次，因为同一段用了两遍。

#label("一处共点") #h(0.4em) 此时恰有一条 #word("AA") 接缝，且没有 #word("BB")。沿唯一的 #word("AA") 切开，把右段倒读，两段就都以 $A$ 结尾。反射只交换这两段，任意这样一对段又能唯一拼回一个反序等价类。故按反序计数的生成函数为 $Q_A$。

#label("两处共点") #h(0.4em) 式（3）只允许以下两种情况。

#block(inset: (left: 11pt))[
  *（i）一条 #word("BB") 接缝。* 其余接缝均为异类。沿 #word("BB") 切开，与上一段同理，贡献 $Q_(B)(z)$。

  *（ii）两条 #word("AA") 接缝。* 沿两缝切开，将最右段倒读，两端就成为以 $A$ 结尾的交替段。中段以 $A$ 起讫，必为 $A (B A)^j$，它总是回文。$j=0$ 包括两缝共享中间一个 $A$ 的情形。给定中段以及无序的两端，拼回去得到唯一的反序等价类。中段的生成函数为 $M(z)=z^2/(1-z^5)$，故此类贡献 $M(z) Q_(A)(z)$。
]

#label("正方形的例外") #h(0.4em) $n=6$ 时只有 #word("AAA") 与 #word("BB")，两者各有两个共点，且各自反序不变。旋转 $90 degree$ 把它们互换，故在 $z^6$ 项应将两个反序类合为一个全等类。一处共点的铺法在这个尺寸上为零。综上，
$ F_(1)(z)=Q_(A)(z), quad
  F_(2)(z)=Q_(B)(z)+frac(z^2,1-z^5)Q_(A)(z)-z^6. $

#align(center, grid(columns: (auto, 50pt, auto), align: center + horizon,
  board((2, 2, 2), display-height: 20mm), [$arrow.r$], board((3, 3), display-height: 20mm)))
#align(center, text(size: 9pt, fill: muted)[图 2　正方形上的 #word("AAA") 旋转四分之一圈即为 #word("BB")。])

#pagebreak()
= 与原猜想的公式对照

令 $D=(1+z^5)(1-z^5)^2$。将式（4）代入式（5），用 $1-z^10=(1-z^5)(1+z^5)$ 通分，得到
$ D Q_(A)(z) &= z^4+z^7+z^10+z^12 = N_A, \
  D Q_(B)(z) &= z^6+z^8+z^10+z^13 = N_B. $
为核对原文给出的分子，设 $R(z)=1+z^2+z^3+z^5+z^7-z^12$。直接展开式（7）给出两个多项式恒等式
$ N_A-z^4 D &= z^7R(z), \
  (1-z^5)N_B+z^2 N_A-2z^6(1-z^5)D &= z^8P(z). $
将第一式除以 $D$，得到 $F_(1)(z)=z^4+z^7R(z)/D$，即 Mathar 的猜想 32。将第二式除以 $(1-z^5)D$，结合式（6）即得式（1），这证明了猜想 33。两个分母的常数项均为 1，等式确定每个 $n>=0$ 的系数。#h(0.3em)$square.stroked$

#label("推论") #h(0.4em) 对每个整数 $k>=0$，有
$ a_(2)(5k+9)=binom(k+2,2). $
*证明.* 以 $B$ 结尾的交替段长度模 5 为 3 或 0，两段相加不能余 4，故第（i）类没有贡献。第（ii）类的中段长 $2+5j$。为使总长余 4，两端必须各取一种，一段长 $2+5r$，另一段长 $5+5s$。每个这样的长度都唯一决定相应的交替段，两端也由长度余数区分。因此等价类与非负整数解 $j+r+s=k$ 一一对应，解数为 $binom(k+2,2)$。#h(0.3em)$square.stroked$

#label("独立核验") #h(0.4em) 在格点上逐砖回溯，以四个砖角重合识别共点，再按棋盘对称去重。对 $0<=n<=30$，固定坐标下的完整铺法共有 7,738 种（含空铺法），去重后的两列计数均与原式相符。原文表 56 中 $1<=n<=50$ 的两列数值也逐项相符。在表外，$n=59$ 时直接枚举得到 66 类，等于 $binom(12,2)$。

#align(center, {
  set text(size: 9.7pt)
  table(columns: (auto,) + (1fr,) * 8, align: center + horizon, inset: (x: 3pt, y: 5pt),
    stroke: none,
    table.hline(stroke: 0.6pt + fine),
    [$n$], [6], [8], [9], [11], [14], [19], [29], [59],
    table.hline(stroke: 0.3pt + fine),
    [$a_(2)(n)$], [1], [1], [1], [3], [3], [6], [15], [66],
    table.hline(stroke: 0.6pt + fine))
})

随附程序还以精确分数核验式（6）与原文的两个有理式。两边分别乘以 $D$ 或 $(1-z^5)D$ 后，差多项式的次数至多为 26，最高次项只可能来自 $z^6(1-z^5)D$ 和 $z^8P(z)$。该差在 $z=2,3, dots,28$ 这 27 个不同点均为零，故恒为零。

= 参考文献

#set text(size: 10pt)
#set par(leading: 0.57em, spacing: 0.58em)
\[1\] Richard J. Mathar. _Paving Rectangular Regions with Rectangular Tiles: Tatami and Non-Tatami Tilings._ 2013. §5.1–5.2，式（58）、（59），表 56。#link(a-one)[arXiv:1311.6135]

\[2\] Richard J. Mathar. _Tilings of Rectangular Regions by Rectangular Tiles: Counts Derived from Transfer Matrices._ 2014, §1. #link(a-two)[arXiv:1406.7788]

\[3\] Silvia Heubach and Toufik Mansour. _Counting Rises, Levels, and Drops in Compositions._ Integers *5* (2005), A11. #link(a-three)[arXiv:math/0310197]

#v(5pt)
#text(size: 9.3pt, fill: muted)[文献检索截至 2026 年 11 月 29 日。以原论文题名、猜想编号及铺砌条件检索到的公开资料中，尚未找到式（58）、（59）的既有完整证明。]
