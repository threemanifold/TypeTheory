set_option autoImplicit false

/-! # λC as an object language: sorts, terms, contexts

The syntax of λC (Definition 6.1.1): the two sorts `*` and `□`, the
pseudoterms, and contexts.  The derivation rules live in `judgement.lean`.
This is a model of the book's system written as ordinary Lean data, so that a
derivation can be built rule by rule with Lean showing the open premises as
goals.  It is used where Lean's own type theory differs from λC, for instance
on impredicativity of `*`.

Usage:  `import TypeTheory.«6.CalculusOfConstructions».«0.Foundation».terms`
        `open LambdaC`
-/

namespace LambdaC

/-- The two sorts of λC: `*` and `□`. -/
inductive Sort' where
  | star  -- *
  | box   -- □
  deriving Repr, DecidableEq

/-- λC pseudoterms (Definition 6.1.1).  One syntactic category covers terms,
types and kinds; the derivation rules decide which pseudoterms are legal. -/
inductive Term where
  | sort (s : Sort')                   -- * or □
  | var  (x : String)                  -- x
  | pi   (x : String) (A B : Term)     -- Πx:A. B
  | lam  (x : String) (A M : Term)     -- λx:A. M
  | app  (M N : Term)                  -- M N
  deriving Repr, DecidableEq


/-- A context is a list of declarations `x : A`, newest first.  The head of the
list is the most recently added declaration, so `(x, A) :: Γ` is the book's
`Γ, x : A`. -/
abbrev Context := List (String × Term)

/-- The variables declared in a context. -/
def Context.dom (Γ : Context) : List String := Γ.map Prod.fst

/-! ## Printing -/

def Sort'.toString : Sort' → String
  | .star => "*"
  | .box  => "□"

def Term.toString : Term → String
  | .sort s     => s.toString
  | .var x      => x
  | .pi x A B   =>
      if x.startsWith "_" then s!"({A.toString} → {B.toString})"       -- dummy binder: an arrow
      else s!"(Π{x}:{A.toString}. {B.toString})"
  | .lam x A M  => s!"(λ{x}:{A.toString}. {M.toString})"
  | .app M N    => s!"({M.toString} {N.toString})"

instance : ToString Sort' := ⟨Sort'.toString⟩
instance : ToString Term  := ⟨Term.toString⟩


def Context.toString (Γ : Context) : String :=
  match Γ.reverse with
  | []   => "∅"
  | decls => ", ".intercalate (decls.map fun (x, A) => s!"{x} : {A}")

instance : ToString Context := ⟨Context.toString⟩


def Term.subst (M : Term) (x : String) (N : Term) : Term :=
  -- This function assumes Barendregt convention: bound variables have distinct names different then all the free ones.
  match M with
  | .sort s => .sort s
  | .var y => if y = x then N else .var y
  | .pi y A B => .pi y (A.subst x N) (B.subst x N)
  | .app A B => .app (A.subst x N) (B.subst x N)
  | .lam y A B => .lam y (A.subst x N) (B.subst x N)

end LambdaC
