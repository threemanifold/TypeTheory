import TypeTheory.«7.EncodingOfLogic».«7».Defs
set_option autoImplicit false

theorem or_elim : ∀ A B C : Prop, or_ A B → (A → C) → (B → C) → C := by?
intro A B C h ac bc
apply h C
exact ac
exact bc
#print or_elim
