// cetz, with one switch: `--input nodraw=1` makes every canvas an empty box.
//
// WHY.  Every panel helper (`dpanel`, `cpanel`) computes the lists it emits as `#metadata`
// OUTSIDE the canvas and then draws from them, so `typst query` — which is all `scanline`,
// `diagram --roundtrip` and `hm-check` ever want — needs none of the ink.  Measured on the note:
// 12.9 s with the 646 canvases, 0.5 s without, and the queried metadata is byte-identical.
// A module, not a dictionary: `cetz.canvas(..)` is a method call, and a dict field cannot be one.
//
// NEVER pass `nodraw` to a `typst compile` that produces a PDF — the pages would come out blank,
// and `pic-meta`'s crop boxes (`./scripts/book pic`) would be measured off empty boxes.
#import "@preview/cetz:0.3.4" as cetzlib

#let draw = cetzlib.draw
#let d = draw
// The two conventions draw with the same pen: a wire is a wire whether it carries an object
// (`circuit.typ`) or a functor (`hm.typ`).  Here, so neither of those files imports the other.
#let lw = 1.1pt         // wire thickness            (S2_124.typ)
#let NODRAW = "nodraw" in sys.inputs
// The placeholder has a NONZERO size on purpose: `hchain(fill: true)` divides by the summed width of
// the pictures it packs, and a zero-width box makes that a division by zero rather than a blank page.
// `--input cdscan=1`: one queryable mark per canvas, ahead of the marks `draw.typ`'s `ar`/`node`
// drop inside it, so a gate can cut the note's mark stream into CANVASES — the unit a commutative
// diagram is one of — without reading the note's source as text.
#let CDSCAN = "cdscan" in sys.inputs
// The mark goes INSIDE the canvas, as its first drawn element: wrapping the canvas in a sequence
// changes what the caller gets back, and `pair`'s `hm-sepx` reads its panel's content tree.
// CETZ'S CANVAS WITHOUT ITS `layout`, for an absolute `length`: cetz wraps the whole drawing in
// `layout(ly => …)` only to read the container's width for a RATIO length, and a `layout` callback is
// re-run for every distinct region it is laid out in — every `measure`, table pass and page position
// round a panel — so each canvas was evaluated about twelve times per compile and the companion ran out
// of memory.  Without it the drawing is a `context`, cached on its location and styles alone.  The
// body is cetz 0.3.4's `canvas` (src/canvas.typ) line for line; a ratio still goes to cetz's own.
#let fixed-canvas(length: 1cm, debug: false, background: none, padding: none, body) = context {
  let (process, styles, util, vector, path-util) = (cetzlib.process, cetzlib.styles, cetzlib.util,
    cetzlib.vector, cetzlib.path-util)
  let aabb = process.aabb
  if body == none { return [] }
  assert(type(body) == array, message: "Incorrect type for body: " + repr(type(body)))
  let length = length.to-absolute()
  assert(length / 1cm != 0, message: "Canvas length must be != 0!")
  let ctx = (
    version: cetzlib.version, length: length, debug: debug, background: background,
    prev: (pt: (0, 0, 0)), style: styles.default,
    transform: ((1, 0, -.5, 0), (0, -1, +.5, 0), (0, 0, 0, 0), (0, 0, .0, 1)),
    nodes: (:), groups: (), marks: (mnemonics: (:), marks: (:)))
  let (ctx, bounds, drawables) = process.many(ctx, body)
  if bounds == none { return [] }
  drawables = drawables.filter(d => not d.hidden)
  drawables = drawables.sorted(key: (cmd) => cmd.at("z-index", default: 0))
  let padding = util.as-padding-dict(padding)
  bounds = aabb.padded(bounds, padding)
  let (offset-x, offset-y, ..) = bounds.low
  let (width, height, ..) = vector.scale(aabb.size(bounds), length)
  box(width: width, height: height, fill: background, align(top, {
    for drawable in drawables {
      let (segment-x, segment-y, _) = if drawable.type == "path" {
        vector.sub(aabb.aabb(path-util.bounds(drawable.segments)).low, bounds.low)
      } else { (0, 0, 0) }
      place(top + left, float: false, if drawable.type == "path" {
        let vertices = ()
        let transform-point((x, y, _)) = (
          (x - offset-x - segment-x) * length, (y - offset-y - segment-y) * length)
        let last-point = none
        for ((kind, ..rest)) in drawable.segments {
          if kind == "sub" {
          } else if kind == "cubic" {
            let pts = rest.map(transform-point)
            if last-point != pts.at(0) { vertices.push(curve.move(pts.at(0))) }
            vertices.push(curve.cubic(pts.at(2), pts.at(3), pts.at(1)))
            last-point = pts.at(1)
          } else {
            let pts = rest.map(transform-point)
            if last-point != pts.at(0) { vertices.push(curve.move(pts.at(0))) }
            for i in range(1, pts.len()) { vertices.push(curve.line(pts.at(i))) }
            last-point = pts.last()
          }
        }
        if drawable.at("close", default: false) { vertices.push(curve.close(mode: "straight")) }
        if type(drawable.stroke) == dictionary and "thickness" in drawable.stroke and type(drawable.stroke.thickness) != std.length {
          drawable.stroke.thickness *= length
        }
        std.curve(stroke: drawable.stroke, fill: drawable.fill,
          fill-rule: drawable.at("fill-rule", default: "non-zero"), ..vertices)
      } else if drawable.type == "content" {
        let (width, height) = std.measure(drawable.body)
        move(dx: (drawable.pos.at(0) - offset-x) * length - width / 2,
          dy: (drawable.pos.at(1) - offset-y) * length - height / 2, drawable.body)
      }, dx: segment-x * length, dy: segment-y * length)
    }
  }))
}
#let canvas-of(body, ..a) = if type(a.named().at("length", default: 1cm)) == ratio { cetzlib.canvas(body, ..a) } else { fixed-canvas(body, ..a) }
#let canvas(..a) = if NODRAW { box(width: 2cm, height: 1cm) } else if CDSCAN {
  // cetz flattens no nesting: a body is an ARRAY of element functions, so the mark is concatenated
  // onto it rather than tupled with it.
  let body = a.pos().at(0)
  canvas-of(draw.content((0, 0), [#metadata((kind: "cd", el: "canvas"))])
    + (if type(body) == array { body } else { (body,) }), ..a.named())
} else { canvas-of(..a.pos(), ..a.named()) }
