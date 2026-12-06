module

public import Rel.Run.Lang.Elab
-- v4.33: a `#guard` evaluates at compile time, so what it runs is imported `meta`
public meta import Rel.Run.Lang.Elab

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The `dpanel` model of a string diagram (9.9b-P3a), ported from freyd's `diag/tool/StringDiagram.lean` and
    `Label.lean`: a wire is a functor, a bead a natural transformation. A `Diagram` is built by `id`, `bead`, `flip`,
    `vcomp`, `beside` and nothing else; objects are rel's `OTy`, and a failure is an `Except String`, never a panic. -/

namespace Rel.Diag

open Rel.Lang

/-! ### The book's geometry -/

/-- The margin the leftmost lane's NAME is written into. -/
def X0 : Float := 1.875
/-- One column: IntroString p. 46's 0.5cm in cetz's own `length: 0.8cm` unit. -/
def DX : Float := 0.625
/-- One row: the height that holds one label clear of the label a row below it. -/
def DY : Float := 1.1
/-- The clear margin east of the object wire. -/
def PAD : Float := 1.85
/-- A label box: `dpanel`'s own character width and the gap it is anchored back from its lane. -/
def LCW : Float := 0.2039 / 0.8
def LDX : Float := 0.12
/-- The half-steps a block of legs is slid by until it fits between the arms' own neighbours. -/
def SLIDE : Array Float := Id.run do
  let mut out := #[0.0]
  for i in [0:12] do
    out := out.push (0.5 * DX * ((i / 2 + 1).toFloat) * (if i % 2 == 1 then -1.0 else 1.0))
  return out

/-- Python's `round(x, n)`: half to EVEN, so a column landing exactly on a half unit rounds as the Python generator does. -/
def roundTo (n : Nat) (x : Float) : Float :=
  let m := (10.0 : Float) ^ n.toFloat
  let y := x * m
  let f := y.floor
  let d := y - f
  let r := if d > 0.5 then f + 1.0 else if d < 0.5 then f
           else if (f / 2.0).floor * 2.0 == f then f else f + 1.0
  r / m

/-- `%g`: six significant digits, no trailing zeros, the spelling `scripts/diagram` emits. -/
def num (x : Float) : String :=
  let x := roundTo 4 x
  let neg := x < 0.0
  let a := if neg then -x else x
  let scaled := (a * 10000.0 + 0.5).floor
  let ip := (scaled / 10000.0).floor
  let fp := scaled - ip * 10000.0
  let digits := (toString (fp.toUInt64.toNat + 10000)).drop 1
  let digits := digits.dropEndWhile (· == '0')
  let s := toString ip.toUInt64.toNat ++ (if digits.isEmpty then "" else "." ++ digits)
  if neg then "-" ++ s else s

/-! ### Wires and labels -/

/-- One wire of a stack: the array functor `F`, the left factor `a×−` of a product, or `a+−` of a sum. -/
inductive Wire where
  | arr
  | timesL (l : OTy)
  | plusL (l : OTy)
  deriving Inhabited, BEq

/-- A label's shape: `sub` an index under its head, `frac` a symmetric division, `seq` parts written in turn, `delim`
    a form closed in its own brackets, `unit` an application set as one unbreakable piece. -/
inductive Lbl where
  | text (s : String)
  | sub (base index : Lbl) (wire : Bool := true)
  | frac (num den : Lbl) (tight : Bool)
  | seq (parts : Array Lbl)
  | delim (o c : String) (body : Lbl)
  | unit (body : Lbl)
  deriving Inhabited, BEq

/-- The flat spelling: a division writes the inline `%`, and a component's index is dropped when `wire` says it is
    the wire the bead stands on. -/
partial def Lbl.flat : Lbl → String
  | .text s => s
  | .sub b _ _ => b.flat
  | .frac n d t => (if t then "(" ++ n.flat ++ ")" else n.flat) ++ "%" ++ d.flat
  | .seq ps => String.join (ps.toList.map Lbl.flat)
  | .delim o c b => o ++ b.flat ++ c
  | .unit b => b.flat

/-- A wire's name; a left factor that is itself a product or sum is bracketed, or the label names another lane. -/
def Wire.label : Wire → String
  | .arr => "F"
  | .timesL l => bracket l ++ "×−"
  | .plusL l => bracket l ++ "+−"
where
  bracket (l : OTy) : String := match l with
    | .prod .. | .sum .. => "(" ++ toString l ++ ")"
    | _ => toString l

/-! ### The panel model -/

/-- Still live: a lane no bead below has eaten, so it reaches whatever bottom edge it ends up under. A picture is
    built before its depth is known, so the bottom edge cannot be a row index yet. -/
def LIVE : Int := -2

/-- A span of rows over which a lane's action carries a converse: `outer` is a `°` lane WEST of the lane (`F(R)°`),
    `inner` one EAST of it (`F(R°)`), both the conjugate `F(R°)°`. `whole` is the `°` of a conversed composite
    `(XY)°`, carried by every lane of it. -/
structure Conv where
  first : Int
  last  : Int
  outer : Bool
  inner : Bool
  whole : Bool := false
  deriving Inhabited

/-- One wire, from the bead that makes it to the bead that eats it: `born = -1` is the top edge, `dies = rows.size`
    the bottom one. `wire` is what the lane IS, so two edges are compared as wires and not as the strings they print as. -/
structure Lane where
  label : String
  born  : Int
  dies  : Int
  wire  : Wire
  x     : Float := 0.0
  pad   : Float := 0.0
  conv  : Array Conv := #[]
  deriving Inhabited

/-- One horizontal cut: the lanes it crosses, outermost first, and the object underneath. -/
structure Cut where
  ws : Array Wire
  o  : OTy
  deriving Inhabited

/-- A cut as text: the lanes, outermost first, then the object, `|`-separated (`F|a`). -/
def Cut.text (c : Cut) : String := "|".intercalate ((c.ws.map Wire.label).push (toString c.o)).toList

/-- What the environment proved about a bead; the emitter matches on these, so a verdict added here is a compile error
    until the mark it draws is decided. -/
inductive Mark where
  | strict | lax | oplax | maps | mapsOplax | spider
  deriving Inhabited, DecidableEq

/-- The word the drawing side reads the mark by. -/
def Mark.key : Mark → String
  | .strict => "strict" | .lax => "lax" | .oplax => "oplax" | .maps => "maps" | .mapsOplax => "maps-oplax"
  | .spider => "spider"

/-- One bead: what it eats, what it makes, what the object wire carries below it, and its mark, if the environment
    gave one. -/
structure Row where
  /-- The bead's label, shape and all: a division stays a fraction inside any composite. -/
  shape : Lbl
  arms  : Array Nat
  legs  : Array Nat
  obj   : String
  /-- The cut the bead is drawn between: the lanes it TOUCHES, over the object wire. -/
  src   : Cut
  tgt   : Cut
  nat   : Option Mark := none
  /-- A map: the bead a display lines up on next after a natural one. -/
  map   : Bool := false
  /-- The lanes the bead STANDS OVER: they run past it inside, and a bead with no arms opens its leg WEST of them. -/
  over  : Array Nat := #[]
  /-- A unit: a family `𝟙 ⟹ W` with no arms and one leg, drawn as a lane born half a row below its row. -/
  unit  : Bool := false
  deriving Inhabited

/-- The flat spelling, for widths, messages and traces. -/
def Row.label (r : Row) : String := r.shape.flat

/-- A picture with an open top and bottom edge, so that composition is a composite of pictures. -/
structure Diagram where
  lanes : Array Lane
  rows  : Array Row
  /-- The lane indices AT each edge, west to east. INVARIANT: `top` is the lane array's own prefix `0,…,top.size-1`,
      every lane a row makes coming after every lane born at the top. -/
  top   : Array Nat
  bot   : Array Nat
  /-- The object each edge stands over, the object wire's label there. -/
  otop  : OTy
  obot  : OTy
  deriving Inhabited

/-! ### The five constructors: nothing else builds a `Diagram` -/

/-- `xs[i]`, or the error that names what indexed past what. -/
def at' {α : Type} (xs : Array α) (i : Nat) (what : String) : Except String α :=
  match xs[i]? with
  | some x => pure x
  | none => throw s!"{what}: index {i} is outside the {xs.size} entries"

/-- The bare wires `ws` over the object `o`: born at the top edge, dying at the bottom, no bead. -/
def Diagram.id (ws : Array Wire) (o : OTy) : Except String Diagram :=
  let lanes := ws.map fun w => { label := w.label, born := -1, dies := LIVE, wire := w : Lane }
  let ix := Array.range lanes.size
  pure { lanes, rows := #[], top := ix, bot := ix, otop := o, obot := o }

/-- ONE bead: `arms` born at the top edge and eaten by it, `legs` made by it and live to the bottom, `over` drawn past
    it. Lanes only: it carries no verdict, so its mark is none and it is no unit. -/
def Diagram.bead (shape : Lbl) (arms legs : Array Wire) (ox oy : OTy) (over : Array Wire := #[])
    (map : Bool := false) : Except String Diagram :=
  let lane (w : Wire) (born dies : Int) : Lane := { label := w.label, born, dies, wire := w }
  let lanes := arms.map (lane · (-1) 0) ++ over.map (lane · (-1) LIVE) ++ legs.map (lane · 0 LIVE)
  let ar := Array.range arms.size
  let ov := Array.range' arms.size over.size
  let lg := Array.range' (arms.size + over.size) legs.size
  let row : Row := { shape, arms := ar, legs := lg, over := ov, obj := toString oy, map,
                     src := { ws := arms, o := ox }, tgt := { ws := legs, o := oy } }
  pure { lanes, rows := #[row], top := ar ++ ov, bot := lg ++ ov, otop := ox, obot := oy }

/-- One lane index shifted from a part's frame into the whole's: a row index moves by the rows drawn above it, and the
    two edge sentinels, `-1` the top and `LIVE` the bottom, do not move. -/
def shiftRow (n : Nat) (i : Int) : Int := if i < 0 then i else i + n

def shiftConv (n : Nat) (cs : Array Conv) : Array Conv :=
  cs.map fun c => { c with first := shiftRow n c.first, last := shiftRow n c.last }

/-- `d` UPSIDE DOWN: what a contravariant lane does to the picture it runs past. Each bead eats what it made and makes
    what it ate; the lanes are re-indexed so the new top edge is again the lane array's prefix. -/
def Diagram.flip (d : Diagram) : Except String Diagram := do
  let n := d.rows.size
  let fr (i : Int) : Int := (n : Int) - 1 - i
  let atBot (l : Lane) : Bool := l.dies < 0 || l.dies ≥ (n : Int)
  let restIx := (Array.range d.lanes.size).filter fun i => !d.bot.contains i
  let keyed ← restIx.mapM fun i => do return (fr (← at' d.lanes i "flip lane").dies, i)
  let order := d.bot ++ (keyed.qsort fun a b => a.1 < b.1).map (·.2)
  let pos (i : Nat) : Except String Nat := match order.findIdx? (· == i) with
    | some p => pure p
    | none => throw s!"flip: lane {i} is neither at the bottom edge nor inside the picture"
  let lanes ← order.mapM fun i => do
    let l ← at' d.lanes i "flip lane"
    return { l with born := if atBot l then -1 else fr l.dies, dies := if l.born < 0 then LIVE else fr l.born,
                    conv := l.conv.map fun c => { c with first := fr c.last, last := fr c.first } }
  let rows ← (Array.range n).mapM fun k => do
    let r ← at' d.rows (n - 1 - k) "flip row"
    let obj ← if k + 1 < n then (·.obj) <$> at' d.rows (n - 2 - k) "flip row" else pure (toString d.otop)
    return { r with arms := ← r.legs.mapM pos, legs := ← r.arms.mapM pos, over := ← r.over.mapM pos,
                    src := r.tgt, tgt := r.src, obj, unit := false : Row }
  return { lanes, rows, top := ← d.bot.mapM pos, bot := ← d.top.mapM pos, otop := d.obot, obot := d.otop }

/-- `d` ABOVE `e`. The two edges must be the SAME cut, and each lane of `e.top` then IS the lane of `d.bot` it
    continues: one wire, not two stacked. -/
def Diagram.vcomp (d e : Diagram) : Except String Diagram := do
  let wires (p : Diagram) (ix : Array Nat) : Except String (Array Wire) :=
    ix.mapM fun i => (·.wire) <$> at' p.lanes i "vcomp lane"
  let (dw, ew) := (← wires d d.bot, ← wires e e.top)
  unless dw == ew && d.obot == e.otop do
    throw s!"a composite is one picture, so the cut it is cut at has to be the same read from either side, and here \
      the upper part ends at `{Cut.text { ws := dw, o := d.obot }}` while the lower one starts at \
      `{Cut.text { ws := ew, o := e.otop }}`"
  let nr := d.rows.size
  let mt := e.top.size
  let emap (j : Nat) : Except String Nat := if j < mt then at' d.bot j "vcomp bot" else pure (d.lanes.size + j - mt)
  let mut lanes := d.lanes
  for j in [0 : mt] do
    let el ← at' e.lanes j "vcomp lane"
    let k ← at' d.bot j "vcomp bot"
    lanes := lanes.modify k fun l => { l with dies := shiftRow nr el.dies, conv := l.conv ++ shiftConv nr el.conv }
  for l in e.lanes.extract mt e.lanes.size do
    lanes := lanes.push { l with born := shiftRow nr l.born, dies := shiftRow nr l.dies, conv := shiftConv nr l.conv }
  let rows ← e.rows.mapM fun r => do
    return { r with arms := ← r.arms.mapM emap, legs := ← r.legs.mapM emap, over := ← r.over.mapM emap : Row }
  return { lanes, rows := d.rows ++ rows, top := d.top, bot := ← e.bot.mapM emap, otop := d.otop, obot := e.obot }

/-- `d` WEST of `e`. The object wire is the EASTMOST one, so `e` owns it and `d` only runs past it; a row of `d` keeps
    its own ends and only picks up the object wire's new label. -/
def Diagram.beside (d e : Diagram) : Except String Diagram :=
  let nt := d.top.size
  let mt := e.top.size
  let dn := d.lanes.size - nt
  let nr := d.rows.size
  let dmap (i : Nat) : Nat := if i < nt then i else i + mt
  let emap (j : Nat) : Nat := if j < mt then nt + j else nt + dn + j
  let esh (l : Lane) : Lane := { l with born := shiftRow nr l.born, dies := shiftRow nr l.dies, conv := shiftConv nr l.conv }
  let lanes := d.lanes.extract 0 nt ++ (e.lanes.extract 0 mt).map esh
    ++ d.lanes.extract nt d.lanes.size ++ (e.lanes.extract mt e.lanes.size).map esh
  let obj := toString e.otop
  let drows := d.rows.map fun r => { r with arms := r.arms.map dmap, legs := r.legs.map dmap, over := r.over.map dmap, obj }
  let rows := drows ++ e.rows.map fun r => { r with arms := r.arms.map emap, legs := r.legs.map emap, over := r.over.map emap }
  pure { lanes, rows, top := Array.range (nt + mt), bot := d.bot.map dmap ++ e.bot.map emap, otop := e.otop, obot := e.obot }

-- two bare lanes composed with themselves stay two lanes, on both edges
#guard match (do let d ← Diagram.id #[.arr, .arr] (.base "A"); let v ← d.vcomp d; pure (v.lanes.size, v.top.size, v.bot.size)) with
  | .ok s => s == (2, 2, 2)
  | .error _ => false

end Rel.Diag
