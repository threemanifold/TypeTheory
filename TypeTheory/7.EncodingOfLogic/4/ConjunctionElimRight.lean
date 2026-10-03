import TypeTheory.«7.EncodingOfLogic».«4».Defs

theorem and_elim_right : ∀ A B : Prop, and_ A B → B := by?
intro A B h
apply h B
intro a
exact λ b : B ↦ b
#print and_elim_right
