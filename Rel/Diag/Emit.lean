module

public import Rel.Diag.Panel

@[expose] public section

/-! The layout and the `dpanel(...)` text of a `Diagram` (9.9b-P3b), ported from freyd's `diag/tool/StringDiagram.lean`
    and `Label.lean`. Each panel is its own frame, so there is no `levels`/`placement`; an index outside an array
    throws, because it is a bug in a `Diagram` constructor. -/

namespace Rel.Diag

open Rel.Lang

/-! ### Label as typst (`Label.lean`) -/

/-- The tree with every component's index dropped, `Lbl.flat`'s rule kept in the tree so a fraction survives. -/
partial def Lbl.bare : Lbl → Lbl
  | .sub b i w => if w then b.bare else .sub b.bare i.bare w
  | .frac n d t => .frac n.bare d.bare t
  | .seq ps => .seq (ps.map Lbl.bare)
  | .delim o c b => .delim o c b.bare
  | .unit b => .unit b.bare
  | l => l

/-- Nested sequences opened out and adjacent text merged, so a tree with no shape in it is ONE `text`. -/
partial def Lbl.norm (l : Lbl) : Lbl :=
  match go l with
  | #[x] => x
  | ps => .seq ps
where
  go : Lbl → Array Lbl
    | .text "" => #[]
    | .text s => #[.text s]
    | .seq ps => ps.foldl (fun acc p => (go p).foldl push acc) #[]
    | .sub b i w => #[.sub b.norm i.norm w]
    | .frac n d t => #[.frac n.norm d.norm t]
    | .delim o c b => go (.seq #[.text o, b, .text c])
    | .unit b => #[.unit b.norm]
  push (acc : Array Lbl) (x : Lbl) : Array Lbl :=
    match acc.back?, x with
    | some (.text a), .text b => acc.pop.push (.text (a ++ b))
    | _, _ => acc.push x

/-- A label as a typst code expression, shape and all: a `raw(…)` only where the tree has no shape. -/
partial def Lbl.typst (l : Lbl) : String :=
  match l.norm with
  | .text s => "raw(\"" ++ (s.replace "\\" "\\\\" |>.replace "\"" "\\\"") ++ "\")"
  | .sub b i _ => "[#" ++ b.typst ++ "#sub[#" ++ i.typst ++ "]]"
  | .frac n d _ => "$frac(#" ++ n.typst ++ ", #" ++ d.typst ++ ")$"
  | .seq ps => "[" ++ String.join (ps.toList.map fun p => "#" ++ p.typst) ++ "]"
  | .delim o c b => (Lbl.seq #[.text o, b, .text c]).typst
  | .unit b => "box(" ++ b.typst ++ ")"

/-- The INK a verdict draws, as the tuple's mark field: the one table for a bead and a unit lane. -/
def Mark.ink : Mark → String
  | .strict => "" | .lax => ", \"pass\"" | .oplax => ", \"passup\""
  | m@.maps | m@.mapsOplax | m@.spider => ", \"" ++ m.key ++ "\""

/-! ### `columns` — how far apart the lanes sit -/

def minA (xs : Array Float) (dflt : Float) : Float := xs.foldl (fun a b => if b < a then b else a) dflt
def maxA (xs : Array Float) (dflt : Float) : Float := xs.foldl (fun a b => if b > a then b else a) dflt

/-- `xs` with slot `j` set to `v`, or the error that names what was written past what. -/
def put {α : Type} (xs : Array α) (j : Nat) (v : α) (what : String) : Except String (Array α) :=
  if h : j < xs.size then pure (xs.set j v h) else throw s!"{what}: index {j} is outside the {xs.size} entries"

/-- A column per lane. The top-born lanes take the grid; a bead's legs are a contiguous `DX` block centred on the arms
    it replaces, slid by half steps until it fits between the arms' own neighbours, so a lane west of the arms stays
    west of the legs. An index outside an array is a bug in a `Diagram` constructor and throws. -/
def columns (p : Diagram) : Except String (Array Lane) := do
  let n := p.rows.size
  let xat (xs : Array (Option Float)) (j : Nat) : Except String (Option Float) := at' xs j "columns x-position"
  let xsOf (xs : Array (Option Float)) (js : Array Nat) : Except String (Array Float) := js.filterMapM (xat xs ·)
  let mut xs : Array (Option Float) := p.lanes.map fun _ => none
  let mut k := 0
  for i in [0 : p.lanes.size] do
    if (← at' p.lanes i "columns lane").born < 0 then
      xs ← put xs i (some (k.toFloat * DX)) "columns x-position"
      k := k + 1
  for i in [0 : n] do
    let r ← at' p.rows i "columns row"
    if r.legs.isEmpty then continue
    let live ← (Array.range p.lanes.size).filterM fun j => do
      let l ← at' p.lanes j "columns lane"
      return (← xat xs j).isSome && l.born < (i : Int) && (i : Int) < l.dies
    let arms ← xsOf xs r.arms
    let over ← xsOf xs r.over
    let livex ← xsOf xs live
    -- A bead with no arms opens its wire east of every live lane, unless it STANDS OVER lanes: then its leg opens one
    -- column west of the outermost.
    let c := if arms.isEmpty then
        if over.isEmpty then maxA livex (-DX) + DX else minA over 1e9 - DX
      else (minA arms 1e9 + maxA arms (-1e9)) / 2.0
    -- A bead giving back as many wires as it takes moves nothing sideways: its legs keep the arms' columns.
    if !arms.isEmpty && r.legs.size == r.arms.size && arms.size == r.arms.size then
      for (lg, v) in r.legs.zip (arms.qsort (· < ·)) do xs ← put xs lg (some v) "columns x-position"
      continue
    let othx ← xsOf xs (live.filter fun j => !r.arms.contains j)
    -- The band the legs take must hold no other live lane, asked of each candidate: a lane exactly AT `c` is neither
    -- west nor east of it.
    let mut got : Array Float := #[]
    for d in SLIDE do
      got := ((List.range r.legs.size).map fun j =>
        c + d + (j.toFloat - (r.legs.size.toFloat - 1.0) / 2.0) * DX).toArray
      let g0 ← at' got 0 "columns leg band"
      let g1 ← at' got (got.size - 1) "columns leg band"
      if othx.all fun x => x < g0 - 1e-6 || g1 + 1e-6 < x then break
    for (lg, v) in r.legs.zip got do xs ← put xs lg (some v) "columns x-position"
  -- A lane opened at the bead that eats it takes the free column beside the neighbour creation order puts it next to.
  for i in [0 : p.lanes.size] do
    if (← xat xs i).isNone then
      let nxt ← (List.range' (i + 1) (p.lanes.size - i - 1)).findSomeM? (xat xs ·)
      let prv ← ((List.range i).reverse).findSomeM? (xat xs ·)
      xs ← put xs i (some (match nxt, prv with
        | some v, _ => v - DX | none, some v => v + DX | none, none => 0.0)) "columns x-position"
  let mut ls : Array Lane ← (Array.range p.lanes.size).mapM fun i => do
    let l ← at' p.lanes i "columns lane"
    match ← xat xs i with
    | some x => pure { l with x }
    | none => throw s!"columns: lane {i} was given no column"
  -- A lane's own NAME is written west of it: a wider name than one column moves every lane west of it west by the
  -- deficit, leaving the order untouched.
  for _ in [0 : ls.size] do
    let mut moved := false
    for i in [0 : ls.size] do
      if moved then continue
      let l ← at' ls i "columns lane"
      if l.label.isEmpty then continue
      let w := LDX + LCW * l.label.length.toFloat + 0.002 + l.pad
      let west := ls.filter fun o => o.x < l.x - 1e-6 && o.born < l.dies && l.born < o.dies
      if west.isEmpty then continue
      let mx := maxA (west.map (·.x)) (-1e9)
      if l.x - mx >= w - 1e-6 then continue
      let d := w - (l.x - mx)
      ls := ls.map fun o => if o.x < l.x - 1e-6 then { o with x := o.x - d } else o
      moved := true
    if !moved then break
  -- The leftmost lane's own name is written into the margin, so the margin holds the wider of a column and that name.
  if ls.isEmpty then return ls
  let lo ← ls.foldl (fun a b => if b.x < a.x then b else a) <$> at' ls 0 "columns lane"
  let gap := if lo.label.length > 1 then
      max DX (LDX + LCW * lo.label.length.toFloat + 0.002 + lo.pad) else DX
  let off := X0 + gap - minA (ls.map (·.x)) 0.0
  return ls.map fun l => { l with x := roundTo 3 (l.x + off) }

/-! ### The frame -/

/-- One panel's own frame, in rows: as deep as its beads, plus the row of headroom the first bead sits below. -/
def framex (p : Diagram) : Nat := max p.rows.size 1 + 1

/-- The box a panel is drawn in: the depth asked for, never shallower than the picture. -/
def frameRows (p : Diagram) (frame : Option Nat) : Nat := max (frame.getD 0) (framex p)

def frameHeight (p : Diagram) (frame : Option Nat) : Float := (frameRows p frame).toFloat * DY

/-- Which lanes the drawing already holds: a lane reaching an edge is held by the panel's own ports, one touching a
    bead that rides the object wire (`nat := none`) by that wire; a bead passes its hold to every lane it eats and
    makes. -/
def heldLanes (p : Diagram) : Except String (Array Bool) := do
  let n := p.rows.size
  let step (h : Array Bool) : Except String (Array Bool) := p.rows.foldlM (fun h r => do
    let ws := r.arms ++ r.legs
    let anyHeld ← ws.anyM (at' h · "heldLanes lane")
    if !ws.isEmpty && (r.nat.isNone || anyHeld) then ws.foldlM (put · · true "heldLanes lane") h else pure h) h
  -- `LIVE` is negative: a lane reaches the bottom by outliving every row or by never having been given a death.
  (List.range (p.lanes.size + 1)).foldlM (fun h _ => step h)
    (p.lanes.map fun l => l.born < 0 || l.dies < 0 || l.dies >= (n : Int))

/-- The clear space between two port labels on one edge: one character, a word space. -/
def EGAP : Float := LCW

/-- An edge's port labels are one row of text: two wires closer than half their labels' widths set the labels into each
    other, so every wire east of a tight pair moves east by the deficit. `edge` is the lanes reaching that edge
    west to east, the object wire (`xo`, labelled `ol`) east of them all. -/
def spreadEdge (ls : Array Lane) (xo : Float) (edge : Array Nat) (ol : String) :
    Except String (Array Lane × Float) := do
  let mut (ls, xo) := (ls, xo)
  for i in [0 : edge.size] do
    let a ← at' ls (← at' edge i "spreadEdge edge") "spreadEdge lane"
    let (bx, bl) ← match edge[i + 1]? with
      | some j => do let b ← at' ls j "spreadEdge lane"; pure (b.x, b.label)
      | none => pure (xo, ol)
    if a.label.isEmpty || bl.isEmpty then continue
    let d := LCW * (a.label.length + bl.length).toFloat / 2.0 + EGAP - (bx - a.x)
    if d > 1e-6 then
      ls := ls.map fun o => if o.x > a.x + 1e-6 then { o with x := roundTo 3 (o.x + d) } else o
      xo := roundTo 2 (xo + d)
  return (ls, xo)

/-! ### `panelCode` -/

def cellL (l : Lbl) : String := l.bare.typst
def cell (s : String) : String := cellL (.text s)

/-- The `°` wires crossed going west, paired from the east: `(x0, x1, both)`, an odd one out shading to the west edge. -/
def pairUp : List Float → List (Float × Float × Bool)
  | a :: b :: t => (b, a, true) :: pairUp t
  | [a] => [(0.0, a, false)]
  | [] => []

/-- The `dpanel(...)` call this panel is. `frame` is a row count; left off, the frame is one row deeper than the panel
    and the beads stand on consecutive rows under its headroom. -/
def panelCode (p : Diagram) (frame : Option Nat) : Except String String := do
  let n := p.rows.size
  let ls ← columns p
  let hh := frameHeight p frame
  let yRow (i : Nat) : Float := (n - i).toFloat * DY
  -- With no lane there is nothing to stand east of, so the object wire IS the first column.
  let xo := roundTo 2 (if ls.isEmpty then X0 else maxA (ls.map (·.x)) X0 + DX)
  let edge (f : Lane → Bool) : Array Nat :=
    (((Array.range ls.size).zip ls).filter (fun (_, l) => f l) |>.qsort fun a b => a.2.x < b.2.x).map (·.1)
  let (ls, xo) ← spreadEdge ls xo (edge (·.born < 0)) (toString p.otop)
  let (ls, xo) ← spreadEdge ls xo (edge (·.dies >= (n : Int))) (toString p.obot)
  -- A `°` lane opens one column on its side of the lane it converses: the outer one west, the inner one east.
  let mut (ls, xo) := (ls, xo)
  -- The gap a west `°` column needs: a bead whose dot sits on the panel's leftmost lane is drawn west of it, so the gap
  -- is that bead's label, estimated at `LCW` a character; `DX` is the floor.
  let convGap (ls : Array Lane) (atX : Float) : Except String Float := do
    if (minA (ls.map (·.x)) 1e9 - atX).abs > 1e-6 then return DX
    let rs ← p.rows.filterM fun r => do
      if r.nat.isNone then return false
      (if r.arms.isEmpty then r.legs else r.arms).anyM fun j => do
        return ((← at' ls j "convGap lane").x - atX).abs < 1e-6
    return maxA (rs.map fun r => LCW * r.label.length.toFloat + 2 * LDX + DX) DX
  -- One column per `°` wire, not per span.
  let mut opened : Array (Nat × Bool) := #[]
  for i in [0 : ls.size] do
    let li ← at' ls i "panelCode lane"
    for c in li.conv do
      if c.whole then continue
      for (west, on) in [(true, c.outer), (false, c.inner)] do
        let x := (← at' ls i "panelCode lane").x
        let dup ← opened.anyM fun (j, w) => do
          return w == west && ((← at' ls j "panelCode lane").x - x).abs < 1e-6
        if !on || dup then continue
        opened := opened.push (i, west)
        let thr := if west then x - 1e-6 else x + 1e-6
        let g ← if west then convGap ls x else pure DX
        ls := ls.map fun o => if o.x > thr then { o with x := o.x + g } else o
        xo := xo + g
  -- A whole `°` opens a column west of every lane that carries it, once per span.
  let wholes : Array (Int × Int) := ls.foldl (fun acc l => l.conv.foldl (fun a c =>
    if c.whole && !a.contains (c.first, c.last) then a.push (c.first, c.last) else a) acc) #[]
  let carried (ls : Array Lane) (s : Int × Int) : Float :=
    minA ((ls.filter fun l => l.conv.any fun c => c.whole && (c.first, c.last) == s).map (·.x)) 1e9
  let mut wholeAt : Array (Int × Int × Float) := #[]
  for s in wholes do
    let m := carried ls s
    let g ← convGap ls m
    ls := ls.map fun o => if o.x > m - 1e-6 then { o with x := o.x + g } else o
    xo := xo + g
    wholeAt := wholeAt.push (s.1, s.2, m)
  let yOf (r : Int) : Float := if r < 0 then hh else if r >= (n : Int) then 0.0 else yRow r.toNat
  -- Every `°` wire `(x, first, last)`: the outer one of a lane west of it, the inner one east, a whole one at the
  -- carrying lane's own pre-shift `x`.
  let wires : Array (Float × Int × Int) := ls.foldl (fun acc l => l.conv.foldl (fun a c =>
      if c.whole then a else
      let a := if c.outer then a.push (l.x - DX, c.first, c.last) else a
      if c.inner then a.push (l.x + DX, c.first, c.last) else a) acc) #[]
    ++ wholeAt.map fun (f, l, m) => (m, f, l)
  -- `(x0, x1, both)`: read row by row, each `°` wire crossed going west from the object toggles `𝒜`/`𝒜ᵒᵖ`.
  let bandsAt (r : Nat) : Array (Float × Float × Bool) :=
    let xs := ((wires.filter fun w => w.2.1 ≤ (r : Int) && (r : Int) ≤ w.2.2).map (·.1)).qsort (· > ·)
    (pairUp xs.toList).toArray
  let mut convs : Array String := #[]
  let mut rr := 0
  while rr < n do
    let bs := bandsAt rr
    let mut k := rr + 1
    while k < n && bandsAt k == bs do k := k + 1
    -- A run's ends meet its neighbours' halfway, so a `°` that changes company mid-run stays one line.
    let y0 := if rr > 0 && !(bandsAt (rr - 1)).isEmpty then (yOf rr + yOf (rr - 1)) / 2.0
      else min hh (yOf rr + DY / 2.0)
    let y1 := if k < n && !(bandsAt k).isEmpty then (yOf (k - 1) + yOf k) / 2.0
      else max 0.0 (yOf (k - 1) - DY / 2.0)
    for (x0, x1, both) in bs do
      convs := convs.push ("(" ++ num x0 ++ ", " ++ num x1 ++ ", " ++ num y0 ++ ", " ++ num y1 ++ ", "
        ++ (if both then "true" else "false") ++ ")")
    rr := k
  let held ← heldLanes p
  let mut beads : Array String := #[]
  let mut objs : Array String := #[]
  for i in [0 : n] do
    let r ← at' p.rows i "panelCode row"
    let y := yRow i
    -- The bar spans the arms, the dot sits on what the bead touches. A bead with no arms stands on the object wire and
    -- writes no reach; its dot sits among its legs only where the drawing holds them already (`held`).
    let xsr ← r.arms.mapM fun j => (·.x) <$> at' ls j "panelCode lane"
    let xsl ← r.legs.mapM fun j => (·.x) <$> at' ls j "panelCode lane"
    let legHeld ← r.legs.anyM (at' held · "panelCode held lane")
    let xsd := if xsr.isEmpty then (if legHeld then xsl else #[]) else xsr
    let reach : Option Float := if xsr.isEmpty then none else some (minA xsr 1e9)
    let dot : Option Float :=
      if xsd.isEmpty || r.nat.isNone then none
      else some (roundTo 4 ((minA xsd 1e9 + maxA xsd (-1e9)) / 2.0))
    -- The mark is written by name for every verdict but the two that ARE the default drawing: a strict bead is the
    -- filled dot and a refuted one (`nat := none`) no dot at all.
    let mark := match r.nat with | none => "" | some m => m.ink
    -- A unit is no bead: it is its leg's own birth, half a row below its row, written on the lane.
    if r.unit then
      objs := objs.push ("(" ++ num (y - DY / 2.0) ++ ", " ++ cell r.obj ++ ")")
    else
      beads := beads.push <| match reach, dot with
        | none, none =>
          if mark.isEmpty then "(" ++ num y ++ ", " ++ cellL r.shape ++ ")"
          else "(" ++ num y ++ ", " ++ cellL r.shape ++ ", black, none, none" ++ mark ++ ")"
        | none, some d =>
          "(" ++ num y ++ ", " ++ cellL r.shape ++ ", black, none, " ++ num d ++ mark ++ ")"
        | some rc, none => "(" ++ num y ++ ", " ++ cellL r.shape ++ ", black, " ++ num rc
            ++ (if mark.isEmpty then "" else ", none" ++ mark) ++ ")"
        | some rc, some d =>
          "(" ++ num y ++ ", " ++ cellL r.shape ++ ", black, " ++ num rc ++ ", " ++ num d ++ mark ++ ")"
      objs := objs.push ("(" ++ num y ++ ", " ++ cell r.obj ++ ")")
  let lanecode (l : Lane) : Except String String := do
    -- A lane born at a unit carries the unit as its own birth, half a row below the unit's row.
    let un : Option Row ← if l.born < 0 then pure none else do
      let r ← at' p.rows l.born.toNat "panelCode lane birth row"
      pure (if r.unit then some r else none)
    let birth := if l.born < 0 then "\"top\""
      else if un.isSome then num (yRow l.born.toNat - DY / 2.0) else num (yRow l.born.toNat)
    let death := if l.dies >= (n : Int) then "\"bot\"" else num (yRow l.dies.toNat)
    let nm := if l.born < 0 || l.dies >= (n : Int) then "none" else cell l.label
    let tail := match un with
      | none => "none"
      | some r => cellL r.shape ++ match r.nat with
        | some m => m.ink
        -- A refuted unit draws no mark, as a refuted bead draws no dot.
        | none => Mark.spider.ink
    return "(" ++ num l.x ++ ", " ++ birth ++ ", " ++ death ++ ", " ++ nm ++ ", " ++ tail ++ ")"
  -- The lane list is `scripts/diagram`'s `made`: a bead's legs are written where the arms they replace stood, not at
  -- the end, because `dnamed` reads that order to decide which segment of a chain of same-named lanes carries the name.
  let made : Array Nat ← do
    let mut m := p.top
    for r in p.rows do
      if r.legs.isEmpty then continue
      let k := match r.arms[0]? <|> r.over[0]? with
        | some a => (m.findIdx? (· == a)).getD m.size
        | none => m.size
      m := m.extract 0 k ++ r.legs ++ m.extract k m.size
    unless m.size == ls.size do
      throw s!"the lane order is built from the top cut and each bead's legs, and that reached {m.size} of {ls.size} \
        lanes: a lane no bead makes and the top cut has not got"
    pure m
  let lanes ← made.mapM fun i => do lanecode (← at' ls i "panelCode lane")
  let tup (xs : Array String) : String :=
    "(" ++ String.intercalate ", " xs.toList ++ (if xs.size == 1 then "," else "") ++ ")"
  let top := (ls.filter (·.born < 0)).map (fun l => "(" ++ num l.x ++ ", " ++ cell l.label ++ ")")
    |>.push ("(" ++ num xo ++ ", " ++ cell (toString p.otop) ++ ")")
  let bot := (ls.filter (·.dies >= (n : Int))).map (fun l => "(" ++ num l.x ++ ", " ++ cell l.label ++ ")")
    |>.push ("(" ++ num xo ++ ", " ++ cell (toString p.obot) ++ ")")
  return "dpanel(" ++ num hh ++ ", " ++ num (roundTo 2 (xo + PAD)) ++ ", " ++ num xo ++ ",\n  "
    ++ tup lanes ++ ",\n  " ++ tup beads ++ ",\n  " ++ tup top
    ++ ",\n  " ++ tup bot
    ++ ",\n  obj: " ++ tup objs
    ++ (if convs.isEmpty then "" else ",\n  convs: " ++ tup convs) ++ ")"

/-- The file head: the panel library, imported from `up` directories above. -/
def fileHead (up : String) : String := s!"#import \"{up}dpanel.typ\": *\n\n"

/-- A panel file: the library import, the picture, and its `nat:` trace. -/
def fileOf (body : String) (nat : String := "") : String :=
  fileHead "../" ++ body ++ nat

end Rel.Diag
