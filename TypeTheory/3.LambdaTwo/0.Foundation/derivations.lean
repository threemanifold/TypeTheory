import TypeTheory.«3.LambdaTwo».«0.Foundation».context

set_option autoImplicit false

/-! # λ2 derivation rules

Usage:  `import TypeTheory.«3.LambdaTwo».«0.Foundation».derivations`
        `open Lambda2`
-/

namespace Lambda2

/-- The (form) rule.  `Γ ⊢ B : *` holds iff `Γ` is a λ2-context and every
free type variable of `B` is declared in `Γ`. -/
def isType (Γ : Context) (B : Ty) : Bool :=
  isContext Γ && B.freeVars.all (tyDom Γ).contains

end Lambda2
