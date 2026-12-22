// shared by the design notes: striped table with a coloured header, column widths that keep the table short
#let soft(c) = c.lighten(88%)
#let head-cell(h) = text(fill: white, weight: "bold", font: "Noto Sans CJK SC", h)

// the pieces of a cell that no line break may split, each in the style it is shown in
#let words(x) = {
  if type(x) == str { x.split(regex("[\\s\\p{Han}\\p{P}&&[^._]]+")).filter(s => s != "").map(s => [#s]) }
  else if type(x) != content { () }
  else if x.func() == raw { x.text.split(regex("\\s+")).filter(s => s != "").map(s => raw(s)) }
  else if x.has("text") { words(x.text) }
  else if x.has("children") { x.children.map(words).flatten() }
  else if x.has("body") { words(x.body) }
  else if x.has("child") { words(x.child) }
  else { () }
}

// `auto` and `fr` columns are sized by content; explicit lengths (pt, cm, %) are kept as given.
// need = widest unwrapped cell, word = widest unbreakable piece, area = sum of the unwrapped cell widths.
// All needs fit: each column gets its need plus slack in proportion. Otherwise width ∝ √area, kept in [word, need]:
// a cell takes about area / width lines, and √area is what minimises their sum. Why not equal shares: a column of
// long paragraphs then gets no more room than one of short labels.
#let col-widths(cols, needs, word, areas, total) = {
  let by-content(c) = c == auto or type(c) == fraction
  let resolve(c) = if type(c) == ratio { c * total } else if type(c) == relative { c.length + c.ratio * total } else { c }
  let sum(xs) = xs.fold(0pt, (a, b) => a + b)
  let left = total - sum(cols.filter(c => not by-content(c)).map(resolve))
  let pool = range(cols.len()).filter(i => by-content(cols.at(i)))
  let w = (:)
  if sum(pool.map(i => needs.at(i))) <= left {
    let all = sum(pool.map(i => needs.at(i)))
    for i in pool { w.insert(str(i), needs.at(i) * (left / all)) }
  } else {
    let lo = word.map(x => calc.min(x, left / pool.len()))
    let root(i) = calc.sqrt(areas.at(i).pt())
    // as CSS flexbox: clamp, then fix the columns at the bound that is violated most, and share out the rest
    while pool.len() > 0 {
      let roots = pool.map(root).sum()
      let want = pool.map(i => left * (root(i) / roots))
      let got = pool.zip(want).map(((i, x)) => calc.max(lo.at(i), calc.min(needs.at(i), x)))
      let over = sum(got) - sum(want)
      let fixed = pool.zip(want, got).filter(((i, x, g)) =>
        calc.abs(over.pt()) < 0.01 or (over > 0pt and g > x) or (over < 0pt and g < x))
      for (i, _, g) in fixed { w.insert(str(i), g); left -= g }
      let done = fixed.map(f => f.first())
      pool = pool.filter(i => i not in done)
    }
  }
  cols.enumerate().map(((i, c)) => if by-content(c) { w.at(str(i)) } else { c })
}

#let tbl(color, cols, head, ..cells) = layout(size => {
  let n = cols.len()
  let column(i) = (head-cell(head.at(i)), ..cells.pos().enumerate().filter(((k, _)) => calc.rem(k, n) == i).map(((_, x)) => x))
  let columns = range(n).map(column)
  let widths = columns.map(c => c.map(x => measure(x).width + 12pt))
  let word = columns.map(c => calc.max(..c.map(words).flatten().map(x => measure(x).width), 0pt) + 12pt)
  table(
    columns: col-widths(cols, widths.map(ws => calc.max(..ws)), word, widths.map(ws => ws.sum()), size.width),
    stroke: none, inset: (x: 6pt, y: 4.5pt),
    fill: (_, y) => if y == 0 { color } else if calc.even(y) { soft(color) } else { white },
    table.header(..head.map(head-cell)),
    ..cells, table.hline(stroke: 0.8pt + color))
})
