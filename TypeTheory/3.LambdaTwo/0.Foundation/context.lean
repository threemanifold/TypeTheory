set_option autoImplicit false

/-! # λ2 as an object language: types, declarations, contexts

The syntax of λ2-types and the definition of a λ2-context
(Definition 3.4.4).  The derivation rules live in `derivations.lean`.  This is a model of the
book's system written as ordinary Lean data and functions.  It is used where
Lean's own type theory differs from λ2, for instance on impredicativity.

Usage:  `import TypeTheory.«3.LambdaTwo».«0.Foundation».context`
        `open Lambda2`
-/

namespace Lambda2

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

/-- A context is a list of declarations, oldest first. -/
abbrev Context := List Decl

/-! ## Printing -/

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

def showCtx (Γ : Context) : String :=
  ", ".intercalate (Γ.map toString)

/-! ## Free variables and domains -/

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
def dom (Γ : Context) : List String := Γ.map Decl.name

/-- Only the type variables declared in `Γ`. -/
def tyDom (Γ : Context) : List String :=
  Γ.filterMap fun
    | .tyVar α => some α
    | .tmVar _ _ => none

/-! ## λ2-contexts (Definition 3.4.4) -/

/-- Rules 2 and 3: may the legal context `Γ` be extended by `d`? -/
def canExtend (Γ : Context) : Decl → Bool
  | .tyVar α   => !(dom Γ).contains α
  | .tmVar x ρ => !(dom Γ).contains x && ρ.freeVars.all (tyDom Γ).contains

/-- Walk the candidate context left to right, extending a legal prefix `Γ`
one declaration at a time.  Rule 1 is the base case: the empty prefix is
legal. -/
def isContextFrom (Γ : Context) : Context → Bool
  | []      => true
  | d :: ds => canExtend Γ d && isContextFrom (Γ ++ [d]) ds

/-- Is the whole list a λ2-context? -/
def isContext (ctx : Context) : Bool := isContextFrom [] ctx

end Lambda2
