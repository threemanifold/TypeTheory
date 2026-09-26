set_option autoImplicit false

/-! # Exercise 3.1, functional version

Same question as `metalean.lean`, but this time we do not ask Lean's
elaborator.  We model λ2-types and declarations as data, implement the
definition of a λ2-context (Definition 3.4.4) ourselves, and enumerate the
orderings with ordinary functional code run by `#eval`.
-/

/-- λ2-types: type variables, arrow types and Π-types. -/
inductive Ty where
  | var   (α : String)          -- α
  | arrow (σ τ : Ty)            -- σ → τ
  | pi    (α : String) (σ : Ty) -- Πα:*. σ
  deriving Repr, DecidableEq

/-- A declaration is either `α : *` or `x : ρ`.  Using two constructors is how
we model the book's two disjoint sets of variables. -/
inductive Decl where
  | tyVar (α : String)          -- α : *
  | tmVar (x : String) (ρ : Ty) -- x : ρ
  deriving Repr, DecidableEq

/-! ## Printing, so the report is readable -/

def Ty.toString : Ty → String
  | .var α        => α
  | .arrow σ τ    =>
      -- parenthesise a left-nested arrow, since → associates to the right
      let l := match σ with
        | .var _ => σ.toString
        | _      => s!"({σ.toString})"
      s!"{l} → {τ.toString}"
  | .pi α σ       => s!"Π{α}:*. {σ.toString}"

instance : ToString Ty := ⟨Ty.toString⟩

instance : ToString Decl where
  toString
    | .tyVar α   => s!"{α} : *"
    | .tmVar x ρ => s!"{x} : {ρ}"

def showCtx (Γ : List Decl) : String :=
  ", ".intercalate (Γ.map toString)

/-! ## The definition of a λ2-context -/

/-- The free type variables of a type.  A `Π` binds its variable, so it is
removed from the free variables of the body. -/
def Ty.freeVars : Ty → List String
  | .var α     => [α]
  | .arrow σ τ => σ.freeVars ++ τ.freeVars
  | .pi α σ    => σ.freeVars.filter (· ≠ α)

/-- The name a declaration introduces. -/
def Decl.name : Decl → String
  | .tyVar α   => α
  | .tmVar x _ => x

/-- `dom(Γ)`: every name declared in `Γ`. -/
def dom (Γ : List Decl) : List String := Γ.map Decl.name

/-- Only the type variables declared in `Γ`. -/
def tyDom (Γ : List Decl) : List String :=
  Γ.filterMap fun
    | .tyVar α => some α
    | .tmVar _ _ => none

/-- Rules 2 and 3: may the legal context `Γ` be extended by `d`? -/
def canExtend (Γ : List Decl) : Decl → Bool
  | .tyVar α   => !(dom Γ).contains α
  | .tmVar x ρ => !(dom Γ).contains x && ρ.freeVars.all (tyDom Γ).contains

/-- Walk the candidate context left to right, extending a legal prefix `Γ`
one declaration at a time.  Rule 1 is the base case: the empty prefix is
legal. -/
def isContextFrom (Γ : List Decl) : List Decl → Bool
  | []      => true
  | d :: ds => canExtend Γ d && isContextFrom (Γ ++ [d]) ds

/-- Is the whole list a λ2-context? -/
def isContext (ctx : List Decl) : Bool := isContextFrom [] ctx

/-! ## Enumerating orderings (same as in `metalean.lean`) -/

def insertEverywhere {α : Type} (a : α) : List α → List (List α)
  | []      => [[a]]
  | b :: bs => (a :: b :: bs) :: (insertEverywhere a bs).map (b :: ·)

def permutations {α : Type} : List α → List (List α)
  | []      => [[]]
  | a :: as => (permutations as).flatMap (insertEverywhere a)

/-! ## The exercise -/

/-- The four declarations.  Replace these with the book's. -/
def decls : List Decl :=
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
