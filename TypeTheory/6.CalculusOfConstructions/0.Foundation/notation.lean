import TypeTheory.«6.CalculusOfConstructions».«0.Foundation».judgement

set_option autoImplicit false

/-! # λC notation: reading and printing terms the way the book writes them

Two things live here.

**Printing.**  Unexpanders teach Lean's pretty printer, and therefore the goal
view, to show
  `Term.sort Sort'.star`  as  `*`
  `Term.var "α"`          as  `α`
  `Term.pi "α" A B`       as  `Πα:A. B`
  `Term.lam "x" A M`      as  `λx:A. M`
  `Term.app M N`          as  `M N`
and a judgement whose context is a literal list as `β : *, x : β ⊢ x : β`,
oldest declaration first, with `∅` for the empty context and `Γ, x : A` when
the context is an abstract `Γ` extended by declarations.

**Reading.**  The brackets `⟪ … ⟫` open a small parser for the same grammar,
so what the goal view shows can be typed back in:
  `⟪Πα:*. α⟫`                    a `Term`
  `⟪β : *, x : β⟫`               a `Context`, written oldest first
  `⟪β : *, x : β ⊢ x : β⟫`       a judgement, i.e. a `Prop`
  `⟪∅ ⊢ M : A⟫`, `⟪Γ ⊢ M : A⟫`, `⟪Γ, x : A ⊢ M : A⟫`
Inside the brackets an identifier bound by an enclosing `Π`, `λ` or context
declaration is an object variable.  Any other identifier is an ordinary Lean
term, such as a `def` of type `Term` or a `Context` variable `Γ`.  A string
literal `"x"` is always the object variable `x`; use it to mention a variable
declared somewhere inside an abstract `Γ`.  Parentheses group as usual.

Outside the brackets `*` and `□` still denote the two sorts, and
`Γ ⊢ M : A` from `judgement.lean` still reads as `Judgement Γ M A`.

Usage:  `import TypeTheory.«6.CalculusOfConstructions».«0.Foundation».notation`
        `open LambdaC`
-/

namespace LambdaC
open Lean PrettyPrinter

/-! ## Sorts, usable anywhere -/

scoped notation "*" => Term.sort Sort'.star
scoped notation "□" => Term.sort Sort'.box

/-! ## The object-language grammar

Everything below is in its own syntax categories, so none of it is ever tried
when Lean parses an ordinary term.  Only the three `⟪ … ⟫` forms at the end
are term syntax. -/

declare_syntax_cat lamC
syntax:max "*" : lamC
syntax:max "□" : lamC
syntax:max ident : lamC                                            -- bound variable, or a Lean term
syntax:max str : lamC                                              -- "x": always the variable x
syntax:max (name := lamCParen) "(" lamC ")" : lamC
syntax:65  (name := lamCApp)   lamC:65 ppSpace lamC:66 : lamC      -- M N, left associative
syntax:10  (name := lamCPi)    "Π" ident ":" lamC:max ". " lamC:10 : lamC
syntax:10  (name := lamCLam)   "λ" ident ":" lamC:max ". " lamC:10 : lamC

declare_syntax_cat lamC_ctxItem
syntax "∅" : lamC_ctxItem                                          -- the empty context
syntax ident : lamC_ctxItem                                        -- a Lean `Context`, e.g. Γ
syntax ident " : " lamC : lamC_ctxItem                             -- a declaration x : A

declare_syntax_cat lamC_ctx                                        -- used by the printer only
syntax lamC_ctxItem,+ : lamC_ctx

scoped syntax:max "⟪" lamC "⟫" : term
scoped syntax:max "⟪" lamC_ctxItem,+ "⟫" : term
scoped syntax:max "⟪" lamC_ctxItem,+ " ⊢ " lamC " : " lamC "⟫" : term

/-! ## Reading: the grammar to constructors -/

/-- Translate an object term.  `bound` lists the variables bound by enclosing
binders and context declarations; those identifiers become `Term.var`. -/
partial def toTerm (bound : List Name) : TSyntax `lamC → MacroM Lean.Term
  | `(lamC| *)       => `(Term.sort Sort'.star)
  | `(lamC| □)       => `(Term.sort Sort'.box)
  | `(lamC| $s:str)  => `(Term.var $s)
  | `(lamC| $x:ident) =>
      if bound.contains x.getId then `(Term.var $(quote x.getId.toString)) else `($x:ident)
  | `(lamC| ($e))    => toTerm bound e
  | `(lamC| $M $N)   => do `(Term.app $(← toTerm bound M) $(← toTerm bound N))
  | `(lamC| Π $x:ident : $A . $B) => do
      `(Term.pi  $(quote x.getId.toString) $(← toTerm bound A) $(← toTerm (x.getId :: bound) B))
  | `(lamC| λ $x:ident : $A . $M) => do
      `(Term.lam $(quote x.getId.toString) $(← toTerm bound A) $(← toTerm (x.getId :: bound) M))
  | _ => Macro.throwUnsupported

/-- Translate a context written oldest first.  Returns the list term, newest
first as `Context` stores it, together with the names it binds. -/
def ctxToTerm (items : Array (TSyntax `lamC_ctxItem)) : MacroM (Lean.Term × List Name) := do
  let mut acc : Lean.Term ← `(([] : Context))
  let mut bound : List Name := []
  for item in items, i in [0:items.size] do
    match item with
    | `(lamC_ctxItem| ∅) =>
        unless i == 0 do Macro.throwUnsupported
    | `(lamC_ctxItem| $Γ:ident) =>
        unless i == 0 do Macro.throwUnsupported
        acc ← `(($Γ : Context))
    | `(lamC_ctxItem| $x:ident : $A) =>
        acc ← `((($(quote x.getId.toString), $(← toTerm bound A)) :: $acc))
        bound := x.getId :: bound
    | _ => Macro.throwUnsupported
  return (acc, bound)

scoped macro_rules
  | `(⟪ $e:lamC ⟫) => toTerm [] e
  | `(⟪ $items:lamC_ctxItem,* ⟫) => do
      let (Γ, _) ← ctxToTerm items.getElems
      pure Γ
  | `(⟪ $items:lamC_ctxItem,* ⊢ $M : $A ⟫) => do
      let (Γ, bound) ← ctxToTerm items.getElems
      `(Judgement $Γ $(← toTerm bound M) $(← toTerm bound A))

/-! ## Printing: constructors back to the grammar -/

private def varIdent (s : StrLit) : Ident := mkIdent (Name.mkSimple s.getString)

/-- Parenthesise a printed child whose syntax kind would otherwise misread.
Lean's parenthesizer already handles the left side of an application; the
argument side and binder types are ours to do. -/
private def parenIf (s : Syntax) (kinds : List SyntaxNodeKind) : UnexpandM (TSyntax `lamC) := do
  if kinds.any s.isOfKind then `(lamC| ($(⟨s⟩))) else pure ⟨s⟩

@[app_unexpander Term.var] def unexpandVar : Unexpander
  | `($_ $x:str) => pure (varIdent x).raw
  | _ => throw ()

@[app_unexpander Term.app] def unexpandApp : Unexpander
  | `($_ $M $N) => do
      let N ← parenIf N [``lamCApp, ``lamCPi, ``lamCLam]
      return (← `(lamC| $(⟨M⟩) $N)).raw
  | _ => throw ()

@[app_unexpander Term.pi] def unexpandPi : Unexpander
  | `($_ $x:str $A $B) => do
      let A ← parenIf A [``lamCApp, ``lamCPi, ``lamCLam]
      return (← `(lamC| Π $(varIdent x) : $A . $(⟨B⟩))).raw
  | _ => throw ()

@[app_unexpander Term.lam] def unexpandLam : Unexpander
  | `($_ $x:str $A $M) => do
      let A ← parenIf A [``lamCApp, ``lamCPi, ``lamCLam]
      return (← `(lamC| λ $(varIdent x) : $A . $(⟨M⟩))).raw
  | _ => throw ()

/-- Split a printed context into an optional abstract base `Γ` and the literal
declarations stacked on it, newest first. -/
private partial def ctxParts (Γ : Lean.Term) : Option Lean.Term × List (StrLit × Lean.Term) :=
  match Γ with
  | `([$es,*]) =>
      let decl? (e : Lean.Term) : Option (StrLit × Lean.Term) :=
        match e with
        | `(($x:str, $T)) => some (x, T)
        | _ => none
      match es.getElems.toList.mapM decl? with
      | some ds => (none, ds)
      | none    => (some Γ, [])
  | `(($x:str, $T) :: $rest) =>
      let (b, ds) := ctxParts rest
      (b, (x, T) :: ds)
  | _ => (some Γ, [])

@[app_unexpander Judgement] def unexpandJudgement : Unexpander
  | `($_ $Γ $M $A) => do
      let (base, ds) := ctxParts Γ
      let mut items : Array (TSyntax `lamC_ctxItem) := #[]
      match base with
      | some b => items := items.push ⟨b.raw⟩
      | none   => if ds.isEmpty then items := items.push (← `(lamC_ctxItem| ∅))
      for (x, T) in ds.reverse do
        items := items.push (← `(lamC_ctxItem| $(varIdent x):ident : $(⟨T⟩)))
      let ctx ← `(lamC_ctx| $items:lamC_ctxItem,*)
      return (← `($(⟨ctx.raw⟩) ⊢ $M : $A)).raw
  | _ => throw ()

end LambdaC
