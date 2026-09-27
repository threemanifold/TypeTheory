import TypeTheory.«3.LambdaTwo».«0.Foundation».context
open Lambda2

set_option autoImplicit false

/-! # Exercise 3.1, functional version

Same question as `metalean.lean`, but this time we do not ask Lean's
elaborator.  λ2-types, declarations and the definition of a λ2-context live
in `0.Foundation/context.lean`; here we only enumerate the orderings and
count with `#eval`.
-/

/-! ## Enumerating orderings (same as in `metalean.lean`) -/

def insertEverywhere {α : Type} (a : α) : List α → List (List α)
  | []      => [[a]]
  | b :: bs => (a :: b :: bs) :: (insertEverywhere a bs).map (b :: ·)

def permutations {α : Type} : List α → List (List α)
  | []      => [[]]
  | a :: as => (permutations as).flatMap (insertEverywhere a)

/-! ## The exercise -/

/-- The four declarations.  Replace these with the book's. -/
def decls : Context :=
  [ .tyVar "α",
    .tmVar "x" (.var "α"),
    .tyVar "β",
    .tmVar "f" (.arrow (.var "α") (.var "β")) ]

def report : IO Unit := do
  let all := permutations decls
  for ctx in all do
    let tag := if isContext ctx then "legal:  " else "illegal:"
    IO.println s!"{tag} {showCtx ctx}"
  IO.println s!"{(all.filter isContext).length} legal contexts out of {all.length}"

#eval report

/-! ## Sanity checks of the rules on small examples -/

-- rule 2: a type variable may not be declared twice
#eval isContext [.tyVar "α", .tyVar "α"]                              -- false
-- rule 3: a term variable needs its free type variables declared
#eval isContext [.tmVar "x" (.var "α"), .tyVar "α"]                   -- false
-- a Π-bound variable is not free, so it need not be declared
#eval isContext [.tyVar "α", .tmVar "x" (.pi "β" (.arrow (.var "α") (.var "β")))]  -- true
-- but a variable that only looks bound is still free outside its Π
#eval isContext [.tyVar "α", .tmVar "x" (.arrow (.pi "β" (.var "β")) (.var "β"))]  -- false
