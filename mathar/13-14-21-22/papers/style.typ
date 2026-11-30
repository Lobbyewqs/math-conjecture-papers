#let ink = rgb("#20292b")
#let muted = rgb("#455756")
#let accent = rgb("#245b59")
#let light = rgb("#a7b9b5")
#let serif = ("Libertinus Serif", "Noto Serif SC", "Source Han Serif SC", "SimSun")
#let sans = ("Noto Sans SC", "Source Han Sans", "Microsoft YaHei")
#let label(body) = text(font: sans, weight: "bold", fill: accent, body)
#let source(page) = "https://arxiv.org/pdf/1311.6135#page=" + str(page)

#let paper(number: 0, name: "", body) = {
  set document(title: name + "——Mathar 第 " + str(number) + " 号猜想",
    author: "OpenAI Codex", date: datetime(year: 2026, month: 11, day: 29),
    keywords: ("矩形铺砌", "四砖共点", "形式幂级数", "Lean 4", "Mathar"))
  set page(paper: "a4", margin: (x: 26mm, top: 24mm, bottom: 21.5mm),
    header: context {
      if counter(page).get().first() > 1 {
        set text(font: sans, size: 8.2pt, fill: muted)
        [#name #h(1fr) Mathar 第 #number 号猜想]
        v(4pt)
        line(length: 100%, stroke: 0.45pt + light)
      }
    },
    footer: context align(center, text(font: serif, size: 9pt, fill: muted,
      counter(page).display("1"))))
  set text(font: serif, size: 12pt, lang: "zh", region: "CN", fill: ink)
  set par(justify: true, leading: 0.83em, spacing: 0.98em)
  set heading(numbering: "1.")
  show heading.where(level: 1): set text(font: sans, size: 14.2pt, weight: "bold", fill: accent)
  show heading.where(level: 1): set block(above: 16pt, below: 9pt)
  show math.equation: set text(font: "New Computer Modern Math")
  show math.equation.where(block: true): set block(above: 10pt, below: 10pt)
  show raw: set text(font: ("DejaVu Sans Mono", "Consolas"), size: 9.5pt)
  show link: set text(fill: accent)
  align(center)[
    #text(size: 23pt, weight: "bold")[#name]
    #v(3pt)
    #text(size: 14.4pt, fill: accent)[Mathar 第 #number 号猜想的组合证明与 Lean 形式化]
    #v(5pt)
    #text(size: 9.6pt, fill: muted)[OpenAI Codex #h(11pt) 2026 年 11 月 29 日]
  ]
  v(8pt)
  body
}

#let summary(body) = block(inset: (x: 10pt), below: 9pt)[
  #set text(size: 10.9pt)
  #label[摘要] #h(0.45em) #body
]

// The marks are inferred from tile heights on both sides of each seam.
#let board(h, word, display-height: 21mm) = {
  let a = if h == 4 { (1, 4) } else { (2, 3) }
  let b = if h == 4 { (4, 1) } else { (3, 2) }
  let groups = word.clusters().map(c => if c == "A" { a } else { b })
  let width = groups.map(g => g.at(0)).sum()
  let xml = "<svg xmlns='http://www.w3.org/2000/svg' viewBox='-3 -3 " + str(10*width+6) + " " + str(10*h+6) + "'>"
  let pos = 0
  let dots = ""
  for (i, group) in groups.enumerate() {
    let (w, dh) = group
    let color = if group == a { "#dcebe8" } else { "#f5e8d4" }
    for bottom in range(0,h,step:dh) {
      xml += "<rect x='" + str(pos*10) + "' y='" + str(bottom*10) + "' width='" + str(w*10) + "' height='" + str(dh*10) + "' fill='" + color + "' stroke='#2d3939' stroke-width='1.05'/>"
    }
    if i > 0 {
      for y in range(dh,h,step:dh) {
        if calc.rem(y,groups.at(i - 1).at(1)) == 0 {
          dots += "<circle cx='" + str(pos*10) + "' cy='" + str(y*10) + "' r='2.35' fill='#a13523'/>"
        }
      }
    }
    pos += w
  }
  image(bytes(xml + dots + "</svg>"), height: display-height,
    alt: "条块 " + word + " 的实际铺法，实心圆标出所有四砖共点")
}

#let plate(pic, caption) = block(width: 100%, above: 8pt, below: 8pt)[
  #align(center)[#pic #v(2pt) #text(font: sans, size: 9pt, fill: muted)[#caption]]
]

#let sample(first, vals, t) = {
  let n = vals.len()
  let fields = ([$n$],) + range(first,first+n).map(i => [#i]) + ([$a_(#t)(n)$],) + vals.map(i => [#i])
  align(center, table(columns: (15mm,) + (12mm,) * n, align: center,
    inset: (x: 1.5pt, y: 3.5pt), stroke: none,
    table.hline(stroke: 0.65pt + light), ..fields.slice(0,n+1),
    table.hline(stroke: 0.3pt + light), ..fields.slice(n+1),
    table.hline(stroke: 0.65pt + light)))
}

#let formal(id, board-height, t, pivot, eqno) = {
  let b = if board-height == 4 { ".bars" } else { ".bricks" }
  [#label[机器命题] #h(0.4em) 下列声明位于 `StripProofs` 命名空间，已由 Lean 4.19.0 检查。]
  let title = "conjecture" + str(id) + " : SeriesIdentity " + b + " " + str(t) + " denominator" + str(id) + " numerator" + str(id)
  block(width: 100%, inset: (x: 8pt, y: 6pt), fill: rgb("#edf3f1"),
    stroke: (left: 1.2pt + accent), raw(title))
  [记原文式（#eqno）的完整分子为 $N$、分母为 $D$。机器命题展开后，对每个自然数 $n$ 断言]
  $ sum_(i=0)^n ([z^i]D) a_(#t)(n-i) = [z^n]N. $
  [若第 $x$ 列的砖片底端为 $y$、距砖左边的偏移为 $i$，则这块砖的左下角为 $(x-i,y)$。两列接缝处的跨缝砖必须一致，两端边界须闭合。逐列记录因此可以还原每块砖，而任意铺法也唯一确定这些记录。接缝两侧均有上下两个砖角的高度各计一次。`drawings_spec` 证明枚举恰好覆盖合法列序列，`tilings_nodup` 证明没有重复。]
  parbreak()
  let valid = if board-height == 4 { 257 } else { 31 }
  [内核在 #valid 种候选列中验证了从空边界可达的每个状态的全部后继，得到含起点的六状态递推。取 $L=#pivot$，有 $deg N<L$ 且 $deg D<=L$。先验证 $n<L$ 的系数，再在 $n=L$ 对六个状态及所有剩余共点数 $0<=u<=#t$ 验证分母卷积为零。单列转移是线性的，零向量遂传至所有 $n>=L$。最后，#raw("conjecture" + str(id) + "_unique") 利用 $D(0)=1$ 证明该等式唯一确定所求系数。]
}

#let refs(id, page, eqno, tbl) = block(above: 10pt)[
  #set text(size: 9.7pt)
  #set par(spacing: 5pt, leading: 0.56em)
  #label[文献与证明文件]

  R. J. Mathar, #emph[Paving Rectangular Regions with Rectangular Tiles: Tatami and Non-Tatami Tilings], 2013, arXiv:1311.6135。
  #link(source(page))[猜想 #id、式（#eqno）]与#link(source(page+1))[表 #tbl]。

  有序分拆中相邻等项的统计可参见 S. Heubach 与 T. Mansour，#link("https://arxiv.org/abs/math/0310197")[#emph[Counting Rises, Levels, and Drops in Compositions]]，Integers 5 (2005), A11。

  配套工程的 #raw("StripProofs/C" + str(id) + ".lean") 给出主定理，`Audit.lean` 列出公理依赖，`Replay.lean` 调用 #link("https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Replay.lean")[Lean 4.19.0 内核重检接口]。
]
