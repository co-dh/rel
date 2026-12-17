module

public import Rel.Run.Lang.Parse
public import Lean
public meta import Rel.Run.Lang.Parse
public meta import Lean

public meta section

/-! The Rel language as a closed Lean syntax category, its one grammar: `rel_program n where` and the program's
    lines define `n : Program`; `Expand.emit` defines what it reads. The grammar has relation constructs only, and no
    production embeds Lean's `term`: `fun x => x`, `let`, `if`, a tuple or a numeral expression is an error
    (a keyword is read only as a name).
    Scope (which run of letters is which names, which name takes arguments) is `Parse`'s: a Lean identifier is read
    back by `Parse.name`/`Parse.word`/`Parse.object` in its scope. -/

namespace Rel.Lang.Embed

open Lean Parser Elab Elab.Command Parser.Command
open Rel.Lang
open Rel.Lang.Parse (P)

/-! ### The grammar -/

/-- Lean reads only declared tokens, so each one-character name of the text grammar (`Parse.isSym`) in the
    Unicode symbol blocks is declared; the ASCII ones are Lean tokens already. -/
def symToks : List Token :=
  [(0xA1, 0xFF), (0x2190, 0x2BFF), (0x1D7D8, 0x1D7E1)].flatMap fun (a, b) => (List.range (b + 1 - a)).filterMap
    fun k => let c := Char.ofNat (a + k)
      if Parse.isSym c && !isLetterLike c && !isSubScriptAlnum c then some c.toString else none

/-- The tokens of the Rel categories' own productions (`where`, `_`, `≜`, …), read from the parser tables. -/
def relGrammarTokens (env : Environment) : List Token :=
  let cats := [`relWord, `relHead, `relObj, `relType, `relLit, `rel, `relParam, `relItem, `relStep, `relStmt]
  cats.flatMap fun n => match (parserExtension.getState env).categories.find? n with
    | none => []
    | some c => let t := c.tables
      let ps := t.leadingParsers ++ t.trailingParsers ++ (t.leadingTable.toList ++ t.trailingTable.toList).flatMap (·.2)
      ps.flatMap fun (p, _) => p.info.collectTokens []

/-- A Lean keyword that is a Rel name, as `ident` never reads it: a word token (`prefix`, `at`, `fun`) that no
    production of the Rel grammar uses. -/
def kwName (env : Environment) (v : String) : Bool :=
  isIdFirst v.front && v.all isIdRest && !(relGrammarTokens env).contains v

/-- One token that `ok` accepts, else the error that `ex` was expected. Read by `tokenFn` alone, so no antiquotation
    is: `$x` is read only where a term is (the category's own), never in an operator's place, where it would make
    the term reach on to the operand after it, on the next line. -/
def tokWhereFn (ok : Environment → String → Bool) (ex : List String) : ParserFn := fun c s =>
  let (n, i) := (s.stackSize, s.pos)
  let s := tokenFn [] c s
  if s.hasError then s else match s.stxStack.back with
    | .atom _ v => if ok c.env v then s else (s.restore n i).mkErrorsAt ex i
    | _ => (s.restore n i).mkErrorsAt ex i

/-- A name Lean reads as a token: a one-character name (`⊤ ≤ ∧ ⇝`), a builtin of `Op.table`, or a Lean keyword
    (`kwName`). -/
def relSymFn : ParserFn := tokWhereFn (ex := ["a name"]) fun env v =>
  (v.length == 1 && Parse.isSym v.front) || (Parse.builtin v).isSome || kwName env v

/-- One of the tokens `ts`, an operator: the syntax DSL's `("∩" <|> "∪")` gives each string an antiquotation `$x`
    of its own (`token.«∩».antiquot`), which takes a juxtaposed `$x` for the operator (`tokWhereFn`). -/
def relOp (ts : List String) : Parser :=
  { fn := tokWhereFn (fun _ v => ts.contains v) (ts.map (s!"'{·}'")), info := { collectTokens := (ts ++ ·) } }

open PrettyPrinter in
@[combinator_formatter relOp] def relOp.formatter (_ : List String) : Formatter := Formatter.visitAtom .anonymous
open PrettyPrinter in
@[combinator_parenthesizer relOp] def relOp.parenthesizer (_ : List String) : Parenthesizer := Parenthesizer.visitToken

/-- An infix operator of `Bin.table`. -/
@[run_parser_attribute_hooks] def binOp : Parser := relOp (Bin.table.map (·.1.toString))

/-- The relation a check, a theorem or a step states. -/
@[run_parser_attribute_hooks] def cmpOp : Parser := relOp ["⊑", "="]

/-- `p`, undone when it fails on a statement that starts with a keyword name: the program ends there, since a Lean
    command after it (`example :`, `prefix:max`, `rel_program`) starts with the same token. -/
def kwBackFn (p : ParserFn) : ParserFn := fun c s =>
  let (n, i) := (s.stackSize, s.pos)
  let t := tokenFn [] c s
  let kw := !t.hasError && match t.stxStack.back with | .atom _ v => kwName c.env v | _ => false
  if kw then atomicFn p c (t.restore n i) else p c (t.restore n i)

def kwBack (p : Parser) : Parser := { p with fn := kwBackFn p.fn }

/-- The operator token of `s`, a node of one atom or the atom itself. -/
partial def atomIn (s : Syntax) : String := match s with
  | .atom _ v => v
  | _ => if s.getNumArgs == 1 then atomIn s[0] else ""

def relSym : Parser := { fn := relSymFn, info := { collectTokens := (symToks ++ ·) } }

/-- `p` read with the tokens the program's text has whatever namespaces are open: a token of more than one
    character that starts with a character of a name (`Parse.isSym`, letter-like) is dropped, so an opened
    notation's `Λ(`, `∋(` or `P(` does not swallow the name `Λ` and its parenthesis. The grammar's own tokens are
    one character each; a word (`end`, `def`) or one starting in ASCII other than a letter is a Lean keyword: a word
    is a Rel name (`kwName`), and a statement it starts that does not parse ends the program (`kwBack`). -/
def relTokenTable (tt : TokenTable) : TokenTable :=
  let keep (t : Token) := t.length == 1 || t.all isIdRest || (t.front.toNat < 128 && !t.front.isAlpha) ||
    !(Parse.isIdCont t.front || Parse.isSym t.front || isLetterLike t.front)
  tt.values.foldl (fun r t => if keep t then r.insert t t else r) {}

def relTokensFn (p : ParserFn) : ParserFn := adaptUncacheableContextFn (fun c => { c with tokens := relTokenTable c.tokens }) p

def relTokens (p : Parser) : Parser := { p with fn := relTokensFn p.fn }

/-- `p` read with the environment's own token table, which `relTokenTable` narrows (`simp?` is a token it drops). The
    token `p` peeked past its end is forgotten, so the program's next line is lexed with the program's tokens again. -/
def leanTokensFn (p : ParserFn) : ParserFn := fun c s =>
  let s := adaptUncacheableContextFn (fun c => { c with tokens := getTokenTable c.env }) p c s
  { s with cache := { s.cache with tokenCache := {} } }

/-- `p`'s tokens are Lean's, already in the table, and no connective of the Rel grammar (`relGrammarTokens`). -/
def leanTokens (p : Parser) : Parser := { fn := leanTokensFn p.fn, info := { p.info with collectTokens := id } }

/-- A declaration ends at its line (§c): juxtaposition never reaches the next line's name. -/
def sameLine : Parser := checkLineEq "the declaration's line"

/-- The next token starts an object, undone: not a word keyword (`from`) nor a connective of the grammar (`⟶ × + ≜ =`),
    which `relSym` would read as a name, so that `A ⟶ B` is not the juxtaposition `A ⟶`. -/
def objStartFn : ParserFn := fun c s =>
  let (n, i) := (s.stackSize, s.pos)
  let t := tokenFn [] c s
  if t.hasError then t else match t.stxStack.back with
    | .atom _ v =>
      if ["[", "(", "⟨"].contains v || (v.length == 1 && !(relGrammarTokens c.env).contains v) then s.restore n i
      else (s.restore n i).mkErrorsAt ["an object"] i
    | _ => s.restore n i

def objStart : Parser := { fn := objStartFn }

open PrettyPrinter in
@[combinator_formatter objStart] def objStart.formatter : Formatter := pure ()
open PrettyPrinter in
@[combinator_parenthesizer objStart] def objStart.parenthesizer : Parenthesizer := pure ()
open PrettyPrinter in
@[combinator_formatter relSym] def relSym.formatter : Formatter := Formatter.visitAtom .anonymous
open PrettyPrinter in
@[combinator_parenthesizer relSym] def relSym.parenthesizer : Parenthesizer := Parenthesizer.visitToken
open PrettyPrinter in
@[combinator_formatter sameLine] def sameLine.formatter : Formatter := pure ()
open PrettyPrinter in
@[combinator_parenthesizer sameLine] def sameLine.parenthesizer : Parenthesizer := pure ()
open PrettyPrinter in
@[combinator_formatter relTokens] def relTokens.formatter (p : Formatter) : Formatter := p
open PrettyPrinter in
@[combinator_parenthesizer relTokens] def relTokens.parenthesizer (p : Parenthesizer) : Parenthesizer := p
open PrettyPrinter in
@[combinator_formatter leanTokens] def leanTokens.formatter (p : Formatter) : Formatter := p
open PrettyPrinter in
@[combinator_parenthesizer leanTokens] def leanTokens.parenthesizer (p : Parenthesizer) : Parenthesizer := p

/-- The tactic after a calc reason, `⊑ := n(args) by gcongr`: Lean's `tacticSeq`, read with Lean's tokens. -/
@[run_parser_attribute_hooks] def byTactic : Parser := leanTokens Tactic.tacticSeq
open PrettyPrinter in
@[combinator_formatter kwBack] def kwBack.formatter (p : Formatter) : Formatter := p
open PrettyPrinter in
@[combinator_parenthesizer kwBack] def kwBack.parenthesizer (p : Parenthesizer) : Parenthesizer := p

/-- Lean's `ident`, then the superscript marks (`Parse.isSup`) that follow with no space, kept in the name: `L⁺` is
    one identifier of the program, as `NE₂` is one of Lean's. -/
partial def supEnd (c : InputContext) (e : String.Pos.Raw) : String.Pos.Raw :=
  if Parse.isSup (c.get e) then supEnd c (c.next e) else e

def relIdentFn (p : ParserFn) : ParserFn := fun c s =>
  let s := p c s
  if s.hasError then s else match s.stxStack.back with
    | .ident (.original lead b trail e) _ (.str q t) pre =>
      let e' := supEnd c e
      if trail.isEmpty && e' != e then
        let s := (s.popSyntax).setPos e'
        let s := whitespace c s
        let t' := t ++ (c.extract e e')
        let info := SourceInfo.original lead b (c.substring e' s.pos) s.pos
        s.pushSyntax (.ident info (c.substring b e') (.str q t') pre)
      else s
    | _ => s

def relIdent : Parser := { ident with fn := relIdentFn ident.fn }

open PrettyPrinter in
@[combinator_formatter relIdent] def relIdent.formatter : Formatter := ident.formatter
open PrettyPrinter in
@[combinator_parenthesizer relIdent] def relIdent.parenthesizer : Parenthesizer := ident.parenthesizer

declare_syntax_cat relWord
declare_syntax_cat relHead
declare_syntax_cat relObj
declare_syntax_cat relType
declare_syntax_cat relLit
declare_syntax_cat rel
declare_syntax_cat relParam
declare_syntax_cat relItem
declare_syntax_cat relStep
declare_syntax_cat relStmt (behavior := both)

-- a word: a name, an element, a number
syntax (name := wId) relIdent : relWord
syntax (name := wNum) num : relWord
syntax (name := wSym) relSym : relWord
syntax (name := wNeg) "-" noWs num : relWord
-- a float, as Lean's scientific literal (`2.5`, `1e-3`, `1.5e10`), read at the object it is used at (`Elab.wordAt`)
syntax (name := wSci) scientific : relWord
syntax (name := wNegSci) "-" noWs scientific : relWord
-- q's date `2024.01.15` and time `2024.01.15D12:30:00.5`, one word with no space inside: Lean's tokenizer reads
-- `2024.01` `.` `15` (`D12` an identifier), so the word is these tokens adjacent, read at its object (`Elab.qForm`)
syntax (name := wDate) scientific noWs "." noWs num : relWord
syntax (name := wStamp) scientific noWs "." noWs num noWs ident noWs ":" noWs num noWs ":" noWs (num <|> scientific) : relWord

syntax (name := hId) relIdent : relHead
syntax (name := hSym) relSym : relHead

syntax:max (name := oWord) relWord : relObj
syntax (name := oList) "[" relObj "]" : relObj
-- `G(B, …)` and `fix(G)`: `fix` is a head read as a name (`Embed.obj`), no token
syntax:max (name := oApp) (priority := high) relWord noWs "(" relObj,+ ")" : relObj
-- juxtaposition in a type is functor application, nested to the right: `N P L A` is `N(P(L(A)))`; the argument stays
-- on the statement's own columns (`colGt`), so the next statement's name is not one
syntax:61 (name := oJux) relIdent colGt objStart relObj:61 : relObj
syntax (name := oParen) "(" relObj ")" : relObj
syntax:60 (name := oProd) relObj:60 "×" relObj:61 : relObj
syntax:60 (name := oSum) relObj:60 "+" relObj:61 : relObj
-- `⟨θ ↦ A⟩`: `A` once per element of the finite object `θ`, laid out as a schema's columns are (F1)
syntax (name := oEach) "⟨" relObj "↦" relObj "⟩" : relObj

syntax (name := tyArrow) ":" relObj "⟶" relObj : relType

syntax (name := lWord) relWord : relLit
syntax (name := lRow) "(" relLit+ "," relLit+ ")" : relLit
syntax (name := lArr) "[" relLit* "]" : relLit
-- a set value `{1,2}`, read in a row's side (`relLit`) where `rLit`'s `{…}` is a relation: one notation, two layers
-- told apart by category (`doc/set-type.zh.typ` §S8); each element juxtaposed items as a row's side
syntax (name := lSet) "{" sepBy(relLit+, ",") "}" : relLit
-- a text `"TK, main"`: Lean's string literal, its escapes as Lean's, the array of its bytes (`Tup.ofText`)
syntax (name := lStr) str : relLit

-- one level, left to right (§c): every infix form takes the level on its left and a primary on its right
syntax:max (name := rId) relIdent : rel
syntax:max (name := rSym) relSym : rel
-- `csp.≼`: Lean reads a qualified symbol name as three tokens (module design §2.3)
syntax:max (name := rQSym) ident noWs "." noWs relSym : rel
syntax:max (name := rApp) relHead noWs "(" rel,+ ")" : rel
syntax:max (name := rObjs) relHead noWs "(" relObj,+ ")" : rel
syntax:max (name := rAppPair) relHead noWs "⟨" rel,+ "⟩" : rel
syntax (name := rParen) "(" rel ")" : rel
-- `⟨a,b,c⟩` is `⟨⟨a,b⟩,c⟩`, left-nested as `A×B×C` and `⟨v ∈ V ↦ e⟩` are; one item is an error (`pairOf`)
syntax (name := rPair) "⟨" rel,+ "⟩" : rel
-- `⟦R₁,…,Rₙ⟧ : A ⟶ [B]`: `x ↦ [b₁,…,bₙ]` with `x Rᵢ bᵢ`, right-nested `cons`, the last `Rₙ τ` (`prim`)
syntax (name := rList) "⟦" rel,+ "⟧" : rel
-- `⟨v ∈ V ↦ e⟩`: the pair of `e` at each element `v` of the finite object `V`, left-nested as a schema is (F1)
-- high priority: `⟨e ∈ θ ↦ b⟩` also reads as a one-item `rPair` of the infix terms, which must not make a choice node
syntax (name := rEach) (priority := high) "⟨" relWord "∈" relWord "↦" rel "⟩" : rel
syntax (name := rJunc) "[" rel "," rel "]" : rel
-- the left fold `⦇R⦈`, `R : 1 + V×E ⟶ V`, index 0 first: on arrays a program reads it from `inl R`, `inr R` (`elabE`)
syntax (name := rFold1) "⦇" rel,+ "⦈" : rel
-- the right fold `⦇R⦈ʳ`, `R : 1 + E×V ⟶ V`, the array read from its end: for a row whose meaning runs right to left
syntax (name := rFoldR) "⦇" rel,+ "⦈ʳ" : rel
-- the right fold with a parameter `⦇e, S⦈ʳₚ : [A]×P ⟶ B` (AOP §3.5 Thm 3.1): the prelude's `foldRP(e, S)`
syntax (name := rFoldRP) "⦇" rel "," rel "⦈ʳₚ" : rel
syntax (name := rLit) "{" relLit,+ "}" : rel
syntax:max (name := rCompl) "∼" rel:max : rel
syntax:max (name := rConv) rel:max "°" : rel
-- `R*`, at the level of `°`, so `R°*`, `R*°` need no parentheses; `*` is no name (`Parse.reserved`)
syntax:max (name := rStar) rel:max "*" : rel
syntax:60 (name := rComp) rel:60 sameLine rel:61 : rel
syntax:60 (name := rBin) rel:60 binOp rel:61 : rel
-- `R | S` is `R S`, written so where juxtaposition would read `f(a)` as an application; `|` is no name
syntax:60 (name := rPipe) rel:60 "|" rel:61 : rel
-- `x $ F`: `x`'s values to the same numbers at the object `F` (the row `$`); at the infix level, left to right
syntax:60 (name := rCast) rel:60 "$" relObj:max : rel
-- `μX : φ`, `νX : φ`, one identifier then the body to the end: below every operator, so an operand only in
-- parentheses
syntax:0 (name := rFix) relIdent ":" rel : rel
-- `col S "v"`, the column `v` of the schema `S`: led by `ident`, since `rel` tries only the ident's own productions at
-- an identifier, and no other production has a string, so `col` stays a name; `atomic`, so `x k` on its own
-- fails at `x` and composes
syntax:max (name := rCol) atomic(relIdent relObj:max str) : rel

syntax (name := pDecl) relWord (relType)? : relParam
syntax (name := iDecl) relWord "≜" rel : relItem

syntax (name := sElems) &"obj" relWord "=" "{" relWord,+ "}" : relStmt
syntax (name := sRange) &"obj" relWord "=" relWord "…" relWord : relStmt
syntax (name := sAlias) &"obj" relWord "=" relObj : relStmt
-- `obj G(X, …) = o`: a parametric object, `o` over the parameters (`ObjDef.pf`)
syntax (name := sPf) &"obj" relWord noWs "(" relWord,+ ")" "=" relObj : relStmt
syntax (name := sNum) &"obj" relWord : relStmt
-- `obj F : f64`: an unbounded object of the atom named so (`atomNames`)
syntax (name := sNumAt) &"obj" relWord ":" ident : relStmt
-- a schema's column `k : K`
syntax relField := relWord ":" relObj
syntax (name := sSchema) &"schema" relWord "=" "{" relField,+ "}" : relStmt
-- `schema S from "dir"`: the schema of the table directory `dir`, read from its `.d` at elaboration (F1)
syntax (name := sSchemaFrom) &"schema" relWord &" from " str : relStmt
-- `schema D = {c ∈ V : A}`: a column `c_v : A` per element `v` of the finite object `V`, in `V`'s order (F1)
syntax (name := sSchemaEach) &"schema" relWord "=" "{" relWord "∈" relWord ":" relObj "}" : relStmt
-- `obj V from "dir" c`: the distinct values of the column `c` of the table directory `dir`, read at elaboration (F1)
syntax (name := sObjFrom) &"obj" relWord &" from " str relWord : relStmt
-- `where t ≜ L`: the table `L` for the input `t` (IO design A.4)
syntax (name := sPrint) &"print" rel ("where" relItem,+)? : relStmt
syntax (name := sCheck) &"check" rel cmpOp rel ("where" relItem,+)? ("by" ident)? : relStmt
syntax (name := sTest) &"test" rel cmpOp rel ("where" relItem,+)? : relStmt
-- IO design A.1: no keyword a table directory, `csv` one CSV file, `csv '\t'` one whose fields a `\t` separates (TSV;
-- any one-byte separator, `,` when none is written); `&`, so `input output csv` stay names
syntax (name := sInput) &"input" relWord relType &" from " (&"csv" (char)?)? str : relStmt
-- `dictionary D : S ⟶ [C]`: the program's one symbol dictionary (§0.2) as the relation `D : sym ⟶ text`, a run-time
-- name as an `input` is, bound to the dictionary the inputs before it grew; `&`, so `dictionary` stays a name
syntax (name := sDict) &"dictionary" relWord relType : relStmt
syntax (name := sOutput)&"output" relWord &" to " (&"csv" (char)?)? str : relStmt
/-- The separator of `(&"csv" (char)?)?` (`sInput`, `sOutput`): none without `csv`, `,` when no char
    is written, else the char, which is one byte; or the node at fault and why. -/
def csvSepOf (o : Syntax) : Except (Syntax × String) (Option UInt8) := if o.getNumArgs == 0 then pure none else
  if o[1].getNumArgs == 0 then pure (some 44) else match o[1][0].isCharLit? with
    | some c => if c.val < 128 then pure (some c.toNat.toUInt8) else .error (o[1], s!"the separator {repr c} is not one byte")
    | none => .error (o[1], "expected the separator as a char literal")
syntax (name := sDefn) relWord ("(" relParam,+ ")")? (relType)? "≜" rel ("⊑" rel)? ("where" relItem,+)? : relStmt
syntax (name := sInfix) "_" relWord "_" "(" relParam,+ ")" (relType)? "≜" rel ("⊑" rel)? ("where" relItem,+)? :
  relStmt
-- Lean's `theorem … := calc` (§3, §8): `theorem` and `calc` stay names (`kwName`), so a Lean `theorem` command
-- after a program still ends it (`kwBack`); the chain alternates terms and reason lines, `t₀ ⏎ := n₁ ⏎ t₁ ⏎ …`, each
-- on its own line, indented past the statement, read from its own position so that juxtaposition reaches along its
-- line (`sameLine`); a reason is `[⊑] := [≜] n[(args)]`, the link `=` when it has no operator
-- a reason cites a theorem at its arguments, `:= estMap(zero, ≥)`, as a definition is applied (`rApp`); `by tac` says
-- how the law is used: `tac` closes the step with the law as `h`, where no `by` matches the law against the step
syntax (name := cReason) (cmpOp)? " := " ("≜")? relWord (noWs "(" rel,+ ")")? (" by " byTactic)? : relStep
syntax (name := cTerm) rel : relStep
syntax relLink := colGt withPosition(relStep) colGt withPosition(relStep)
-- a hypothesis: `e = f`, `e ⊑ f`, or a test applied; above level 0, so no fixed point `μX : φ` starts one; `h : e = f`
-- names it for a calc reason `:= h` (`atomic`: a hypothesis may start with a word)
syntax relHyp := (atomic(relWord " : "))? rel:1 (cmpOp rel:1)?
-- `by lemma(G, …)` applies the lemma to the declared functors `G`, … first: a statement on `G(R)` holds the unfolded
-- `PF.map`, from which no unifier recovers `G`, so the citation names it (`Embed.certify`)
syntax (name := sTheorem) &"theorem " relWord ("(" relParam,+ ")")? (&" on " rel:max)? (&" if " relHyp,+ " then ")? (":")?
  rel cmpOp rel (" := " &"calc" colGt withPosition(relStep) relLink+)? (" by " ident (noWs "(" relWord,+ ")")?)? : relStmt

-- `φ : G₁ ⇝ G₂` (P4 = J, architecture §8.2): `φ` is lax natural from the relator `G₁` to `G₂`. It reads as the theorem
-- `φLax(R : α ⟶ β) : G₁(R) φ ⊑ φ G₂(R)`, which `by lemma` certifies as any theorem's `by` does (`Embed.laxDecl`)
syntax (name := sLax) relWord ":" relWord "⇝" relWord (" by " ident (noWs "(" relWord,+ ")")?)? : relStmt

/-- A Lean declaration, read with Lean's tokens by Lean's own parser (`Embed.elabLean`). -/
@[run_parser_attribute_hooks] def leanDecl : Parser := leanTokens Command.declaration
-- `lean theorem t … := proof` (CALC-LEAN L5): a Lean theorem over `Core.Rel`, the program's names its `rel`s; its own
-- leading word, as `theorem` alone starts the Rel theorem (§3) that L8 retires
syntax (name := sLean) &"lean " leanDecl : relStmt

/-- A program's statements, each at its own position, read with the program's tokens (`relTokens`). -/
@[run_parser_attribute_hooks] def relStmts : Parser := relTokens (many (withPosition (kwBack (categoryParser `relStmt 0))))

-- one block, so the program's lines stay as they are (no per-line keyword) and its scope runs through them
syntax (name := relProgram) (docComment)? "rel_program " ident " where" relStmts : command
/-- A variant of a program: its definitions, the `where` ones in place of those of their names, its checks and
    theorems dropped (they state the base's own values), and only the declarations up to the definition `upto` names. -/
syntax (name := relVariant) (docComment)? "rel_program " ident &" from " ident (&" upto " relWord)? " where" relStmts :
  command


/-! ### From syntax to the AST, in the state of `Parse` -/

abbrev C := ReaderT FileMap P

def posOf (s : Syntax) : C Lang.Pos := do
  let p := (← read).toPosition (s.getPos?.getD 0); pure ⟨p.line, p.column + 1⟩

def failAt {α : Type} (s : Syntax) (m : String) : C α := do throw ⟨← posOf s, m⟩

/-- `p` run on `t`, the text of the token `s`, in the current scope, to its end. -/
def onText {α : Type} (s : Syntax) (t : String) (p : P α) : C α := do
  let q ← posOf s
  let whole : P α := do let a ← p; if (← Parse.peek).isSome then Parse.expected "the end of the token" else pure a
  match whole.run { (← get) with cs := t.toList.toArray, i := 0, line := q.line, col := q.col } with
  -- a token's reads leave only the constants they resolved (`used`); the rest is the token's own
  | .ok (a, t) => do modify ({ · with used := t.used }); pure a
  | .error e => throw e

/-- The source text of a token: an identifier as Lean reads it, a number, a symbol. A name that is a Lean keyword
    is written bare, `prefix`, and comes as its atom (`kwName`). -/
def tokText (s : Syntax) : String := match s with
  | .ident _ _ n _ => n.toString (escape := false)
  | .atom _ v => v
  | _ => if s.isOfKind numLitKind then s[0].getAtomVal else ""

/-- A word's text: a float token as Lean's tokenizer read it (`Elab.numParts` reads it back), every other one through
    `Parse.word`; the sign of `-3`, `-2.5` written before it. -/
def wordOf (s : Syntax) : C String := match s.getKind with
  | ``wNeg => do pure ("-" ++ (← onText s[1] (tokText s[1]) Parse.word))
  | ``wSci => sci s[0]
  | ``wNegSci => do pure ("-" ++ (← sci s[1]))
  -- its source text, the tokens adjacent (`noWs`)
  | ``wDate | ``wStamp => match s.getSubstring? (withLeading := false) (withTrailing := false) with
    | some t => pure t.toString
    | none => failAt s "expected a date"
  | _ => onText s (tokText s[0]) Parse.word
where sci (t : Syntax) : C String := match t.isScientificLit?, t[0].isAtom with
  | some _, true => pure t[0].getAtomVal
  | _, _ => failAt t "expected a number"

/-- A word, or a qualified name `m.x` read as a term reads it (`Parse.name`: the resolver's refusal is the error):
    a `by` reason and a `where` item's name. -/
def nameOf (s : Syntax) : C String := match s[0] with
  | .ident _ _ c _ => if c.isAtomic then wordOf s else onText s (tokText s[0]) Parse.name
  | _ => wordOf s

/-- The names a run of letters is, each where it starts: `Parse.name` to the end of the token. -/
partial def namesOf (s : Syntax) (t : String := tokText s) : C (List (Lang.Pos × String)) :=
  onText s t go
where go : P (List (Lang.Pos × String)) := do
  if (← Parse.peek).isNone then return []
  let p ← Parse.pos; let n ← Parse.name
  if n == "" then Parse.expected "a term"
  pure ((p, n) :: (← go))

partial def hasJux (s : Syntax) : Bool := s.getKind == ``oJux || s.getArgs.any hasJux

partial def obj (s : Syntax) : C OExp := match s.getKind with
  | ``oWord => match s[0].getKind with
    | ``wNeg => failAt s "expected an object"
    | _ => onText s (tokText s[0][0]) Parse.object
  | ``oList => do pure (.list (← obj s[1]))
  | ``oParen => obj s[1]
  | ``oProd => do pure (.prod (← obj s[0]) (← obj s[2]))
  | ``oSum => do pure (.sum (← obj s[0]) (← obj s[2]))
  | ``oEach => do pure (.each (← posOf s[0]) (← obj s[1]) (← obj s[3]))
  -- `F A`, as `F(A)`
  | ``oJux => do match ← onText s (tokText s[0]) (Parse.objectHead true) with
    | .name p n | .var p n => pure (.app p n [← obj s[1]])
    | _ => failAt s[0] "expected a declared object"
  -- `μ(G)`: the head `μ` is a name here, not a declared object; any other head is the declared parametric object
  | ``oApp => do
    let args ← s[2].getSepArgs.toList.mapM obj
    if tokText s[0][0] == "μ" then match args with
      | [a] => pure (.fix (← posOf s[0]) a)
      | _ => failAt s "μ( ) takes one object, G or G(B, …)"
    else match ← onText s (tokText s[0][0]) (Parse.objectHead true) with
      -- a variable takes no objects: an applied upper-case name is `P(A)` or a declared one (`Elab.oty`)
      | .name p n | .var p n => pure (.app p n args)
      | _ => failAt s[0] "expected a declared object"
  | _ => failAt s "expected an object"

/-- `: A ⟶ B`, its objects possibly object variables (§e). -/
def typeOf (s : Syntax) : C (OExp × OExp) := do
  modify fun st => { st with vars := true }
  let t := (← obj s[1], ← obj s[3])
  modify fun st => { st with vars := false }; pure t

partial def litItem (s : Syntax) : C Tup := match s.getKind with
  | ``lWord => do pure (.leaf (← wordOf s[0]))
  | ``lRow => do pure (.pair (← tup s[1].getArgs) (← tup s[3].getArgs))
  | ``lStr => match s[0].isStrLit? with | some t => pure (Tup.ofText t) | none => failAt s "expected a string"
  | ``lSet => do pure (.set (← s[1].getSepArgs.toList.mapM fun e => tup e.getArgs))
  | _ => do pure (.arr (← s[1].getArgs.toList.mapM litItem))
where tup (xs : Array Syntax) : C Tup := do
  match ← xs.toList.mapM litItem with | [t] => pure t | ts => pure (.arr ts)

/-- A side's item list, each item a primary and, unless juxtaposed, the builtin infix operator before it. -/
abbrev Items := List (Option (Lang.Pos × Bin) × Lang.Expr)

/-- `e` is no infix name standing where an operand is. -/
def infixFree (e : Lang.Expr) : C Unit := do
  if let .name p n := e then if ← Parse.isInfix n then
    throw ⟨p, s!"`{n}` is an infix operator: it stands between two terms, `R {n} S`"⟩

/-- Juxtaposition of the terms, left to right. -/
def seq : List Lang.Expr → Lang.Expr
  | x :: xs => xs.foldl .comp x
  | [] => default

mutual

/-- `⟨a,b,c⟩`, the comma list `s`: `⟨⟨a,b⟩,c⟩`, as the pair of a schema is nested. -/
partial def pairOf (p : Lang.Pos) (s : Syntax) : C Lang.Expr := do
  let xs ← s.getSepArgs.mapM expr
  match xs[0]? with
  | some x => if xs.size < 2 then failAt s "`⟨R⟩` has one component: a pair needs two" else pure ((xs.extract 1 xs.size).foldl (.pair p) x)
  | none => failAt s "`⟨R⟩` has one component: a pair needs two"

/-- The body of `⦇R⦈`; `⦇w, S⦈` is `⦇[w, S]⦈`. -/
partial def foldArg (p : Lang.Pos) (s : Syntax) : C Lang.Expr := do
  match ← s.getSepArgs.mapM expr with
  | #[r] => pure r
  | #[w, r] => pure (.junc p w r)
  | _ => failAt s "a fold takes one term `⦇R⦈` or two `⦇w, S⦈`, the sum `[w, S]`"

/-- A term: its items folded left to right, a declared infix name taking the primary after it (§c). -/
partial def expr (s : Syntax) : C Lang.Expr := do
  match ← items s with
  | (none, e) :: xs => do infixFree e; go e xs
  | _ => failAt s "expected a term"
where
  go (e : Lang.Expr) : Items → C Lang.Expr
  | [] => pure e
  | (some (p, o), b) :: xs => do infixFree b; go (.bin p o e b) xs
  | (none, b@(.name p n)) :: xs => do
    if !(← Parse.isInfix n) then go (.comp e b) xs else match xs with
      | (none, c) :: ys => do infixFree c; go (.inf p n e c) ys
      | _ => throw ⟨p, s!"`{n}` is an infix operator: it stands between two terms, `R {n} S`"⟩
  | (none, b) :: xs => go (.comp e b) xs

partial def items (s : Syntax) : C Items := do
  match s.getKind with
  | ``rComp => pure ((← items s[0]) ++ (← prim s[s.getNumArgs - 1]).map (none, ·))
  -- composition as juxtaposition is, its right operand no infix name (`R | ≼ S` is no term)
  | ``rPipe => match ← prim s[2] with
    | b :: bs => do infixFree b; pure ((← items s[0]) ++ (b :: bs).map (none, ·))
    | [] => failAt s[2] "expected a term"
  -- `x $ F` is `x` composed with the row `$` at the target `F`
  | ``rCast => do pure ((← items s[0]) ++ [(none, .op (← posOf s[1]) (.prim "$") [← obj s[2]] [])])
  | ``rBin =>
    let some o := Bin.table.lookup (atomIn s[1]).front | failAt s[1] "expected an operator"
    match ← prim s[2] with
    | b :: bs => pure ((← items s[0]) ++ (some (← posOf s[1], o), b) :: bs.map (none, ·))
    | [] => failAt s[2] "expected a term"
  | _ => do pure ((← prim s).map (none, ·))

/-- A primary: the terms a run of letters is, `∼` on the first and `°` on the last of them (§c). -/
partial def prim (s : Syntax) : C (List Lang.Expr) := do
  let p ← posOf s
  match s.getKind with
  | ``rId | ``rSym => do (← namesOf s[0]).flatMapM fun (p, n) => atomOf s p n none none none
  | ``rQSym => do (← namesOf s s!"{tokText s[0]}.{tokText s[2]}").flatMapM fun (p, n) => atomOf s p n none none none
  | ``rParen => pure [← expr s[1]]
  -- a fixed point: `X` in scope in the body only
  | ``rFix => do
    let (c, x) := match (tokText s[0]).toList with | c :: cs => (c, String.ofList cs) | [] => (' ', "")
    unless Parse.isFix c do failAt s "expected a term"
    Parse.fresh ⟨p.line, p.col + 1⟩ x (← get).taken
    let k := (← get).known
    modify fun st => { st with known := (x, 0) :: k }
    let b ← expr s[2]
    modify fun st => { st with known := k }
    pure [.fix p (c == 'μ') x b]
  | ``rPair => pure [← pairOf p s[1]]
  | ``rList => do
    -- `⟨R₁, ⟨…, Rₙ τ⟩cons⟩cons`: `cons` the list's own algebra, the terms the text reads as
    let τ ← atomOf s p "τ" none none none
    let τ := τ ++ [.op p (.prim elemsRow.sym) [] []]
    let cons ← atomOf s p "cons" none none none
    let rec nest : List Lang.Expr → Lang.Expr
      | [] => seq τ
      | [x] => seq (x :: τ)
      | x :: xs => seq (.pair p x (nest xs) :: cons)
    pure [nest (← s[1].getSepArgs.toList.mapM expr)]
  -- `v` in scope in the body only; the elements of `V` are read where it is elaborated (`Elab.elabE`), an object
  -- variable's at each use
  | ``rEach => do
    let v ← wordOf s[1]
    let o ← onText s[3] (tokText s[3][0]) Parse.object
    Parse.fresh (← posOf s[1]) v (← get).taken
    let k := (← get).known
    modify fun st => { st with known := (v, 0) :: k }
    let b ← expr s[5]
    modify fun st => { st with known := k }
    pure [.each p v o b]
  | ``rJunc => pure [.junc p (← expr s[1]) (← expr s[3])]
  | ``rFold1 => pure [.fold p false (← foldArg p s[1])]
  | ``rFoldR => pure [.fold p true (← foldArg p s[1])]
  | ``rFoldRP => pure [.app p "foldRP" [← expr s[1], ← expr s[3]]]
  | ``rCol => do
    unless s[0].getId == `col do failAt s[0] "a string is a column name, read only as `col S \"v\"`"
    let some c := s[2].isStrLit? | failAt s[2] "expected a column name, a string"
    pure [.col p (← obj s[1]) c]
  | ``rLit => pure [.lit p (← s[1].getSepArgs.toList.mapM fun r => do match ← litItem r with
      | .pair a b => pure (a, b)
      | _ => failAt r "expected '('")]
  | ``rCompl => match ← prim s[1] with
    | e :: es => pure (.compl p e :: es)
    | [] => failAt s "expected a term"
  | ``rConv => match (← prim s[0]).reverse with
    | e :: es => pure ((.conv (← posOf s[1]) e :: es).reverse)
    | [] => failAt s "expected a term"
  -- `e*` on the last of the terms, as `°`: the prelude's `star(e)` (`μX : 𝟙 ∪ e X`), its notation
  | ``rStar => match (← prim s[0]).reverse with
    | e :: es => do pure ((.app (← posOf s[1]) "star" [e] :: es).reverse)
    | [] => failAt s "expected a term"
  | k =>
    -- Lean gives every category `$x`, at any quotation depth: outside a quotation it is no term of the language
    if s.isAntiquot then failAt s "`$` is no term of the Rel language: an antiquotation has no place in a program"
    -- a head with its arguments; `⊤(X,X)` reads as terms and as objects, a `choice` of both
    -- a juxtaposed object (`oJux`) is a type's; in a term, juxtaposition is composition, so that reading is dropped
    let alts := if k == choiceKind then s.getArgs else #[s]
    let alts := alts.filter fun a => !(a.getKind == ``rObjs && hasJux a && alts.any (·.getKind == ``rApp))
    let find (k : SyntaxNodeKind) := alts.find? (·.getKind == k)
    let some a := alts[0]? | failAt s "expected a term"
    unless [``rApp, ``rObjs, ``rAppPair].contains a.getKind do failAt s "expected a term"
    match (← namesOf a[0][0]).reverse with
    | (q, n) :: ns => do
      let init ← ns.reverse.flatMapM fun (p, m) => atomOf s p m none none none
      pure (init ++ (← atomOf s q n (find ``rApp) (find ``rObjs) (find ``rAppPair)))
    | [] => failAt s "expected a term"

/-- The name `n` at `p`: `app` its parenthesised terms, `objs` the same parentheses
    read as objects, `pair` a pair right after it; each `none` when not written so. -/
partial def atomOf (s : Syntax) (p : Lang.Pos) (n : String) (app objs pair : Option Syntax) : C (List Lang.Expr) := do
  -- a parenthesis right after a name applies it (§c), so after a name taking no arguments it is an error, never a
  -- term composed after it; a pair right after it is composed after it
  let compose := s!"write `{n} (…)` or `{n}|(…)` to compose"
  let after : C (List Lang.Expr) := match app, objs, pair with
    | none, none, some q => do pure [← pairOf (← posOf q[1]) q[2]]
    | none, none, none => pure []
    | _, _, _ => failAt s s!"`{n}` takes no arguments; {compose}"
  let args (a : Syntax) : C (List Lang.Expr) := a[2].getSepArgs.toList.mapM expr
  -- the program's names, then the kernel table, then the resolver's (§2.3)
  let st ← get
  let ar := (st.known.lookup n).orElse fun _ =>
    if (Parse.builtin n).isSome then none else (st.ext n).bind fun e => if e.isInfix || !e.isDef then none else some e.arity
  match ar, Parse.builtin n with
  | some 0, _ => do pure (.name p n :: (← after))
  | some _, _ => match app with
    | some a => do pure [.app p n (← args a)]
    | none => failAt s "expected '('"
  | none, some (.index _, _) => match objs.map (·[2].getSepArgs) with
    | some #[o] => do
      -- a position is a number word read by `String.toInt?`, as every number word is, its sign included
      let w ← if o.getKind == ``oWord then wordOf o[0] else pure ""
      match w.toInt? with
      | some k => if 0 ≤ k ∧ k < 2^63 then pure [.op p (.index k.toNat) [] []]
                  else failAt o s!"at( ) takes a position from 0 that fits a long, found {w}"
      | none => failAt o s!"at( ) takes a position, a number from 0, found '{w}'"
    | _ => failAt s "at( ) takes a position, a number from 0"
  | none, some (o, 0) => match objs with
    -- the parenthesis is the builtin's objects, and nothing else
    | some os => do
      try pure [.op p o (← os[2].getSepArgs.toList.mapM obj) []]
      catch e => throw ⟨e.pos, e.msg.map (· ++ s!": `{n}(…)` gives `{n}` its objects; {compose}")⟩
    | none => match app with
      | some _ => failAt s s!"`{n}` takes objects, not terms; {compose}"
      | none => do pure (.op p o [] [] :: (← after))
  | none, some (o, _) => match pair, app with
    | some q, _ => do pure [.op p o [] [← pairOf (← posOf q[1]) q[2]]]
    | none, some a => do pure [.op p o [] (← args a)]
    | none, none => failAt s "expected '('"
  | none, none =>
    if (← get).thms.contains n || ((← get).ext n).any (·.thm) then throw ⟨p, s!"`{n}` is a theorem, not a relation"⟩
    -- a name no scope gives, applied: the elaborator names it unknown
    if !(← Parse.isInfix n) then match app, objs with
      | some a, _ => do pure [.app p n (← args a)]
      | none, some _ => throw ⟨p, s!"unknown name '{n}'"⟩
      | none, none => do pure (.name p n :: (← after))
    else if app.isSome || objs.isSome then failAt s s!"`{n}` is an infix operator: write `R {n} S`, not `{n}(R, S)`"
    else pure [.name p n]

end

end Rel.Lang.Embed
