set_option autoImplicit false
-- while holes remain, bound names are "unused"; do not warn about that
set_option linter.unusedVariables false


def M := λ α : Type ↦ λ β : Type ↦ λ γ : Type ↦ λ f : α → β ↦ λ g : β -> γ ↦ λ x : α ↦ g (f x)

-- Step 0.  The question itself: M has *some* type.
example := (M : _)

-- Step 1.  The outermost constructor of M is `λ α : Type ↦ …`.  Only
-- (abst₂) produces such a term, and its conclusion has the form Πα:*. σ.
-- So the type starts with Πα:*, and σ is the type of the body in the
-- context α : *.  That body is the new, smaller problem.
example := (M : ∀ α : Type, _)

example := (M : ∀ α β : Type, _)
example := (M : ∀ α β γ : Type, _)
example := (M : ∀ α β γ : Type, (α → β) → _)
example := (M : ∀ α β γ : Type, (α → β) → (β → γ) → _)
example := (M : ∀ α β γ : Type, (α → β) → (β → γ) → α → _)

section LastType
variable (α β γ : Type) (f : α → β) (g : β → γ) (x : α)
example := (f x : β)
example := (g (f x) : γ)
end LastType

example := (M : ∀ α β γ : Type, (α → β) → (β → γ) → α → γ)
