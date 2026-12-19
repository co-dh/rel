module

public import Rel.Run.Lang.Schema
public import Rel.Run.Lang.Embed
public import Rel.Lang.GenSound
public meta import Rel.Run.Lang.Schema
public meta import Rel.Run.Lang.Embed
public meta import Rel.Lang.GenSound

@[expose] public section
/-! The text front end's `Schema` (PLAN D.11) on a frame of two columns, key `k` and value `v`, as `TestFrame`'s `[K×N]`: the schemas each
    function builds and their refusals. A `rel_module` writes a schema as `schema [k : K, …]` and a column as its
    projection: `TestSchema`. -/

namespace Rel.Lang.TestSchema

open Rel.Lang.Schema

def kv : Schema := [("k", .long), ("v", .long)]

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: no column 'price' in schema [k, v]
-/
#guard_msgs in
example := col kv "price"

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: column 'v' appears twice in schema [v, v]
-/
#guard_msgs in
example := ok (kv.rename "k" "v")

-- the schema each function builds
def sel := ok (kv.select ["v"])
#guard sel.1 == [("v", .long)]

def exc := ok (kv.exclude ["v"])
#guard exc.1 == [("k", .long)]

def ren := ok (kv.rename "v" "w")
#guard ren.1.names == ["k", "w"]

def der := ok (kv.derive "u" (.comp (col kv "v") (Tm.cut1 succRow (.uni (Alg.col ((List.range 64).map Int64.ofNat))))))
#guard der.1.names == ["k", "v", "u"]

/-! The join of `kv` with `kw`, on `k`. -/

def kw : Schema := [("k", .long), ("w", .long)]

#guard common kv kw == ["k"]

def jn := ok (kv.join kw)
#guard jn.1.names == ["k", "v", "w"]

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: no common column in schemas [k, v] and [w]
-/
#guard_msgs in
example := ok (kv.join [("w", .long)])


end Rel.Lang.TestSchema
