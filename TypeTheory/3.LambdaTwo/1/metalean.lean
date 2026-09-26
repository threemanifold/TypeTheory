import Lean
open Lean Elab Term Meta

set_option autoImplicit false

/-! # Exercise 3.1: counting legal contexts

Given a handful of declarations, how many orderings of them form a legal
λ2-context?
-/
structure Decl where
  name : String
  type : String

instance : ToString Decl where
  toString d := s!"{d.name} : {d.type}"

def decls : List Decl :=
  [ ⟨"α", "Type"⟩,
    ⟨"x", "α"⟩,
    ⟨"β", "Type"⟩,
    ⟨"f", "α → β"⟩ ]

/-- All ways of inserting `a` somewhere into a list. -/
def insertEverywhere {α : Type} (a : α) : List α → List (List α)
  | []      => [[a]]
  | b :: bs => (a :: b :: bs) :: (insertEverywhere a bs).map (b :: ·)

/-- All orderings of a list. -/
def permutations {α : Type} : List α → List (List α)
  | []      => [[]]
  | a :: as => (permutations as).flatMap (insertEverywhere a)

/-- Turn the text of a type into Lean syntax, e.g. `"α → β"` into the syntax
tree of `α → β`.  Nothing is type-checked yet; this is only parsing. -/
def parseType (s : String) : TermElabM Term := do
  match Parser.runParserCategory (← getEnv) `term s with
  | .ok stx    => return ⟨stx⟩
  | .error msg => throwError "cannot parse `{s}`: {msg}"

/-- Turn a context `x₁ : T₁, …, xₙ : Tₙ` into the syntax of the Π-type
`(x₁ : T₁) → … → (xₙ : Tₙ) → Unit`.  Lean elaborates the binders of a Π-type
left to right, adding each one to the local context before looking at the
next, which is exactly the well-formedness condition for contexts. -/
def telescope (ctx : List Decl) : TermElabM Term := do
  let mut body ← `(Unit)
  for d in ctx.reverse do
    let x := mkIdent (Name.mkSimple d.name)
    let T ← parseType d.type
    body ← `(($x : $T) → $body)
  return body

/-- Ask the elaborator whether the context is legal.  We turn off Lean's usual
error recovery so that a bad context raises an exception instead of being
silently patched with `sorry`. -/
def isLegal (ctx : List Decl) : TermElabM Bool := do
  let stx ← telescope ctx
  try
    withoutErrToSorry do
      let _ ← elabType stx
      synthesizeSyntheticMVarsNoPostponing
    return true
  catch _ =>
    return false

def showCtx (ctx : List Decl) : String :=
  ", ".intercalate (ctx.map toString)

/-- The command that runs the experiment.  Write `#count_contexts` on a line by
itself and read the result in the infoview. -/
elab "#count_contexts" : command => Command.liftTermElabM do
  let all := permutations decls
  let mut legal : Nat := 0
  for ctx in all do
    if ← isLegal ctx then
      legal := legal + 1
      logInfo m!"legal:   {showCtx ctx}"
    else
      logInfo m!"illegal: {showCtx ctx}"
  logInfo m!"{legal} legal contexts out of {all.length}"

#count_contexts
