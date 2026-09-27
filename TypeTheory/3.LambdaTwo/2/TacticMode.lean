set_option autoImplicit false

/-

Rules read backwards:
  (abst₂) / (abst)   →  `intro x`        raise a flag, strip one binder
  (appl)             →  `apply h`        goal becomes what `h` still needs
  (var)              →  `exact h`        close the goal with a name in Γ

The file keeps checking (with a warning) as long as `sorry` remains.  Add
tactics above it, one at a time, and delete it at the end.
-/

def M : ∀ α β γ : Type, (α → β) → (β → γ) → α → γ := by?
  -- ⊢ (α β γ : Type) → (α → β) → (β → γ) → α → γ
  intro α        -- (abst₂) backwards: flag α : *
  -- α : Type  ⊢ (β γ : Type) → (α → β) → (β → γ) → α → γ
  intro β

  intro γ

  intro (f : α → β)

  intro (g : β → γ)

  intro (x : α)

  apply g

  apply f

  exact x

-- #print M
