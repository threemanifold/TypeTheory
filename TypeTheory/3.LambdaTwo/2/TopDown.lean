set_option autoImplicit false
-- while holes remain, bound names are "unused"; do not warn about that
set_option linter.unusedVariables false

/-! # Exercise 3.2, top-down

Same term as in `bottom-up.lean`, but now we start from the *type* and
work outside-in.  At each step we read one more constructor of the term,
decide which rule must have produced it, and write down the corresponding
piece of the type.  What we do not know yet stays a hole `_`.

Each `example := (M : T)` line is a checked claim "M has a type of shape T".
Lean stays silent when the claim is consistent and complains when it is not,
but it never shows you what it put in the holes.  If you want to peek,
change `example :=` to `#check`.
-/

def M := λ α : Type ↦ λ β : Type ↦ λ γ : Type ↦ λ f : α → β ↦ λ g : β -> γ ↦ λ x : α ↦ g (f x)

-- Step 0.  The question itself: M has *some* type.
example := (M : _)

-- Step 1.  The outermost constructor of M is `λ α : Type ↦ …`.  Only
-- (abst₂) produces such a term, and its conclusion has the form Πα:*. σ.
-- So the type starts with Πα:*, and σ is the type of the body in the
-- context α : *.  That body is the new, smaller problem.
example := (M : ∀ α : Type, _)

-- Step 2.  Your turn: the body starts with `λ β : Type ↦ …`.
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
