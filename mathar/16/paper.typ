#set document(title: "五行矩形上的条砖铺砌与四砖共点分布——Mathar 第 16 号猜想的证明",
  author: "OpenAI Codex", date: datetime(year: 2026,month: 11,day: 29),
  keywords: ("榻榻米铺砌", "直四连方", "Mathar 第 16 号猜想", "生成函数", "Lean 4"))
#let ink = rgb("#222d31")
#let accent = rgb("#1c555d")
#let muted = rgb("#4d6263")
#let linecol = rgb("#b8c8c6")
#let serif = ("Libertinus Serif","Noto Serif SC","Source Han Serif SC","SimSun")
#let sans = ("Noto Sans SC","Source Han Sans","Microsoft YaHei")
#set text(font: serif,size: 11.7pt,lang: "zh",region: "CN",fill:ink)
#set par(justify: true,leading: .90em,spacing: 1.03em)
#set page(paper: "a4",margin: (x: 24mm, top: 23mm, bottom: 22mm),
  header: context {if counter(page).get().first()>1 {
    set text(font:sans,size:8.3pt,fill:muted)
    [五行矩形上的条砖铺砌与四砖共点分布 #h(1fr) Mathar 第 16 号猜想]
    v(3pt); line(length:100%,stroke:.45pt+linecol)
  }},footer:context align(center,text(size:9pt,fill:muted,counter(page).display("1"))))
#set heading(numbering:"1.")
#show heading.where(level:1): set text(font:sans,size:15.4pt,weight:"bold",fill:accent)
#show heading.where(level:1): set block(above:14pt,below:8pt)
#show math.equation: set text(font:"New Computer Modern Math")
#show math.equation.where(block:true): set block(above:8pt,below:8pt)
#show raw: set text(font:("DejaVu Sans Mono","Consolas"),size:9.1pt)
#show link: set text(fill:accent)
#let tag(s)=text(font:sans,weight:"bold",fill:accent,s)
#let source="https://arxiv.org/pdf/1311.6135#page=22"
#let data="https://arxiv.org/pdf/1311.6135#page=24"
#let previous="https://arxiv.org/abs/1406.7788"
#let narrow="https://arxiv.org/pdf/2206.04437#page=7"
#let cap(body)=align(center,text(font:sans,size:9.15pt,fill:muted,body))

// The picture uses the exact coordinates of every rectangle in a single top-free block.
#let board(slots,marks:()) = {
  let unit=15
  let length=4*(1+slots.sum())
  let xml="<svg xmlns='http://www.w3.org/2000/svg' viewBox='-2 -2 "+str(length*unit+4)+" 79'>"
  let rect(x,y,w,h,fill)="<rect x='"+str(x*unit)+"' y='"+str(y*unit)+"' width='"+str(w*unit)+"' height='"+str(h*unit)+"' fill='"+fill+"' stroke='#2a3a3b' stroke-width='1.15'/>"
  for i in range(0,length,step:4) {xml+=rect(i,0,4,1,"#fff0d6")}
  let x=0
  for j in range(4) {
    xml+=rect(x,1,1,4,"#bfd9d5"); x+=1
    if j < 3 { for h in range(slots.at(j)) {
      for r in range(1,5) {xml+=rect(x,r,4,1,"#eaf0ee")}; x+=4
    } }
  }
  for m in marks {xml+="<circle cx='"+str(unit*m.at(0))+"' cy='"+str(unit*m.at(1))+"' r='2.8' fill='#af442e' stroke='white' stroke-width='.55'/>"}
  image(bytes(xml+"</svg>"),format:"svg",width:70mm)
}

#align(center)[
  #text(font:sans,size:21.5pt,weight:"bold",fill:ink)[五行矩形上的条砖铺砌与四砖共点分布]
  #v(3pt)
  #text(size:15pt,fill:accent)[Mathar 第 16 号猜想的证明]
  #v(4pt)
  #text(font:sans,size:9.5pt,fill:muted)[OpenAI Codex　·　2026 年 11 月 29 日]
]
#v(7pt)
#line(length:100%,stroke:.65pt+linecol)

#tag[摘要]　用 $1 times 4$ 的砖铺满 $5 times n$ 的矩形，竖砖总会留下一个边行。沿中间三行读出竖砖后，每四块构成一组，组内恰有三个可插入横砖的位置。我们用这一分解证明 Mathar 第 16 号猜想，并求出以四砖共点数为第二变量的生成函数。两条公式都用 Lean 4 从单位列的砖块截面独立验证。

= 问题与主定理

棋盘与砖的边沿单位格线放置，砖可旋转。固定棋盘坐标，旋转或镜像后砖的位置发生改变，就另计一种铺法。设 $a_(n,t)$ 为恰有 $t$ 个内部格点由四块不同砖的角共同占据的铺法数。零共点铺法又称榻榻米铺砌。空棋盘有一种铺法，$a_(0,0)=1$。由于每块砖面积为 4，任何可铺宽度 $n$ 都是 4 的倍数。#link(source)[［1］]

#tag[定理 1]　令 $x=z^4$。五行棋盘的零共点生成函数为
$ T_0(z)=sum_(n>=0) a_(n,0) z^n = -1+x+ 2/(1-x-3x^2-3x^3-x^4). $ <main>
这就是 Mathar 在 2013 年预印本第 22 页提出的式（40）。前五个非零系数对应宽度 $0,4,8,12,16$，依次为 $1,3,8,20,52$。第 2 节解释系数 3 的两个来源，第 3 节将计数推广到任意共点数。#link(source)[［1，猜想 16］]

#align(center,board((1,0,1)))
#cap[图 1　一个 $5 times 12$ 零共点铺法。四块浅绿色竖砖均留下顶行。顶行在第 4、8 列后换砖，两道接缝都落在下方横砖的内部。]

#v(3pt)
#align(center,table(columns:(30mm,)+(15mm,)*7,align:center,stroke:none,inset:(x:2pt,y:4pt),
  table.hline(stroke:.7pt+linecol),[宽度 $n$],[4],[8],[12],[16],[20],[24],[28],
  table.hline(stroke:.4pt+linecol),[零共点铺法],[3],[8],[20],[52],[138],[362],[952],
  [全部铺法],[3],[15],[75],[371],[1 833],[9 057],[44 753],table.hline(stroke:.7pt+linecol)))
#cap[表 1　固定棋盘坐标时的计数。两行分别对应四砖共点为零和共点数任意。#link(data)[［1，表 34］]]

#pagebreak()
= 四块竖砖的分组与三个插入位置

#tag[分解引理]　每种非空铺法都能唯一切成两类块。一类是宽 4、五行全横的块 $H$。另一类块有四块同向竖砖，按从左到右排列。在相邻两块竖砖之间，可以插入任意多叠横砖。每叠 $S$ 由四块上下对齐的横砖组成。称竖砖穿过的四行为本组的核心行，余下的一个边行连续铺横砖。空出顶行、空出底行是组的两种方向。

*证明。* 每一列至多容纳一块竖砖，而且每块竖砖都穿过中间三行。因此，两个相邻的竖砖列之间，中间三行各自铺着长度为 4 的横砖，左右边界相同。棋盘两端也有同样性质。把所有这样的全横列段，每四列读成一叠，暂时只记录中间三行与竖砖的位置。

在竖砖的序列中忽略这些叠，取一段极大的同向竖砖，例如都空出顶行。它的左右分别是占用顶行的竖砖或棋盘边缘。夹在两端之间的顶行必须整段铺横砖。其长度等于本段竖砖数再加上若干个 4，故本段竖砖数是 4 的倍数。空出底行的情形同理。于是每一段从左至右每四块一组，组间或端部的每叠独立成为一个 $H$。

一组的总宽为 $4+4r$，其中 $r$ 是插入的叠数。把空出的边行用横砖铺满，并按各组及 $H$ 的顺序拼接，就恢复了原先的竖砖位置。固定所有竖砖之后，每一行剩余的每个连续空段都只能从一端按四格一块铺满，故恢复结果唯一。反过来，任取这样的块序列，同一构造给出完整铺法。#h(1fr)$square$

#tag[定理 1 的证明]　一组四块竖砖之间有三个位置。一个位置若插入相邻的两叠 $S$，这两叠的接缝上，四个核心行之间出现三个四砖共点。其余核心行接缝至少有一侧是单块竖砖，内部没有四角相遇。再看核心行与边行的交界。在任何组内的核心行接缝上，横坐标相对于块左边界模 4 等于此前竖砖数，即 1、2 或 3。边行的砖缝却全在 4 的倍数处，因此交界处也没有四砖共点。

因此，零共点时每个位置可选插零叠或一叠。每多一叠就多 4 列。在一个指定方向上，单组的生成多项式为
$ R_0=x(1+x)^3=x+3x^2+3x^3+x^4. $
块 $H$ 的端面有四个内部接缝高度，含竖砖的块只有一个，在顶行下方或底行上方。两端面共有的每个高度恰给一个四砖共点。因此 $H$ 只能单独出现，有竖砖的块必须上下交替。空棋盘、单独的 $H$、首组有两种方向的非空组串合计为
$ T_0=1+x+2 sum_(m>=1) R_0^m=-1+x+2/(1-R_0). $
例如宽度 8 有六种单组铺法（两个方向各有三个插入位置），另有两种由方向相反的两组拼成的铺法，合计八种。#h(1fr)$square$

#pagebreak()
= 任意共点数的生成函数

用 $y$ 标记四砖共点。一个插入位置若放 $h>=1$ 叠，产生 $3(h-1)$ 个共点；放零叠时无共点。记 $b=1-x y^3$、$a=b+x$。该位置的权重和与单一方向的整组权重和分别是
$ 1+sum_(h>=1) x^h y^(3(h-1))=a/b, quad R=x(a/b)^3. $

#align(center,board((2,0,0),marks:((5,2),(5,3),(5,4))))
#cap[图 2　在第一、二块竖砖之间连放两叠横砖。红点是接缝上的全部三个四砖共点，顶行在此处由一块横砖穿过。]

相邻两块的新增共点数只取决于它们的端面。

#align(center,table(columns:(30mm,30mm,30mm,30mm),align:center,stroke:none,inset:(x:2pt,y:4pt),
  table.hline(stroke:.65pt+linecol),[两块全横],[全横与竖砖组],[两组同向],[两组反向],
  table.hline(stroke:.35pt+linecol),[4 个点],[1 个点],[1 个点],[0 个点],table.hline(stroke:.65pt+linecol)))

令 $H_*$ 表示紧接在一个 $H$ 后面、允许立即停止的续铺生成函数。令 $V_*$ 表示紧接在一个指定方向竖砖组后面的同类函数。反射对称性使两个方向的续铺数相同。由端面交集得到
$ H_* = 1 + x y^4 H_* + 2 y R V_*, quad
  V_* = 1 + x y H_* + (1+y) R V_*. $
第一式中全横块相接增加四个点，全横块与任一竖砖组相接增加一个点。第二式中相反方向的两组增加零个点，同方向的两组增加一个点。空棋盘或首块没有左端共点，故总生成函数为 $F=1+x H_*+2R V_*$。

#tag[定理 2]　设 $F(z,y)=sum_(n,t>=0) a_(n,t) z^n y^t$，并仍取 $x=z^4$。定义
$ B=b^3, quad A=x a^3, quad u=1-x y^4, quad v=u+x y, $
$ D=u (B-(1+y)A)-2x y^2 A, quad C=B+(y-1)A. $
则在整数系数形式幂级数环中有
$ F(z,y)=(D+x C+2 A v)/D. $
*证明。* 将 $R=A/B$ 代入两条续铺方程，解得 $H_*=C/D$、$V_*=B v/D$。代入首块分解式即得结论。$D$ 关于 $z$ 的常数项为 1，商的全部系数因此唯一。取 $y=0$ 就恢复定理 1。取 $y=1$ 可得全体铺法的普通生成函数 $(1-x)^3 / ((1-x)^4-2x)$，与 Aggarwal 和 Ram 的定理 2.8 在本棋盘上的特例吻合。#link(narrow)[［3］] #h(1fr)$square$

#pagebreak()
= 从单位列到 Lean 定理

形式化从一列的实际砖块截面出发。一个横砖截面占一格，并记录从砖左端起算的偏移 $0,1,2,3$；一个竖砖截面占四格。`shapes_exhaustive` 证明，高度和为五的任意截面列只可能是五个横截面，或一个竖截面加上位于一端的横截面。相邻列按行匹配横砖的延续偏移，棋盘两端的偏移必须闭合。从截面高度累加得到同侧两个砖角所处的纵坐标，左右两侧坐标的交集恰为该竖线上的四砖共点。

`raw_spec` 与 `raw_nodup` 证明零共点的合法截面图被完整枚举，每幅只出现一次。`weighted_spec` 与 `weighted_nodup` 对每个给定的共点数作同样验证。实际可用的后继列与一个 37 状态的转移系统逐项对应。它包含起点、4 个对齐横截面状态、8 个竖截面状态，以及 $2 times 4 times 3=24$ 个边行错开的横截面状态。`exact_weights` 逐状态核实后继和新增共点数。

#tag[多项式证书]　对每个状态 $s$，写下一个双变量多项式 $P_s$。令 $e_s$ 表示该状态是否可作为棋盘右端，转移 $s arrow q$ 的共点数为 $c$。Lean 以整数系数精确检查
$ P_s=e_s D + sum_(s arrow q) z y^c P_q. $
证书在起点取 $P_s=D+x C+2 A v$。下表列出其余状态，$i$ 为横砖偏移，在错位列中指核心行的偏移；$j in {1,2,3}$ 为边行相对核心行的偏移差模 4。

#align(center,table(columns:(49mm,65mm),align:(left,center),stroke:none,inset:(x:4pt,y:3pt),
  table.hline(stroke:.65pt+linecol),[状态],[证书多项式 $P_s$],table.hline(stroke:.35pt+linecol),
  [对齐的横砖列],[$z^(3-i) C$],
  [竖砖列，边行偏移 $i$],[$z^(3-i) a^(3-i) b^i v$],
  [错位的横砖列],[$z^(3-i+4-j) a^(3-j) b^(j-1) v$],table.hline(stroke:.65pt+linecol)))

每步转移都带一个 $z$，故宽度 $n+1$ 的续铺系数由宽度 $n$ 的系数确定。`equation40` 给出原式的唯一展开，`joint_unique` 给出定理 2 对所有 $n,t$ 的唯一展开，`joint_zero` 核实两种计数在 $t=0$ 时相同。

#tag[数值复核]　独立程序按坐标逐块放置矩形，对宽度 $0$ 至 $28$ 的全部 56 108 种铺法直接数四个砖角相遇的格点。每个宽度的完整分布均与定理 2 一致。Mathar 表 34 刊出的 12 个总数及 108 个按共点数细分的数值也全部吻合。#link(data)[［1，第 24 页］]

#set text(size:9.75pt)
#set par(leading:.64em,spacing:.74em)
#tag[文献与研究状态]

［1］R. J. Mathar. #emph[Paving Rectangular Regions with Rectangular Tiles: Tatami and Non-Tatami Tilings]. 2013. #link(source)[arXiv:1311.6135，猜想 16，式（40）]。

［2］R. J. Mathar. #emph[Tilings of Rectangular Regions by Rectangular Tiles: Counts Derived from Transfer Matrices]. 2014. #link(previous)[arXiv:1406.7788]。

［3］M. Aggarwal, S. Ram. #emph[Generating Functions for Straight Polyomino Tilings of Narrow Rectangles]. 2022. #link(narrow)[arXiv:2206.04437，命题 2.5、定理 2.8–2.9]。

［2］给出普通铺砌计数，［3］还按竖砖数分类。此次文献检索未找到直接证明［1］式（40）的更早论文。本稿的首证优先权仍待独立核查。
