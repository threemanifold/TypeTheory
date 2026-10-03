import TypeTheory.«7.EncodingOfLogic».«4».Defs

theorem and_elim_left : ∀ A B : Prop, and_ A B → A := by?
intro A B h
apply h A
--exact λ a : A ↦ λ b : B ↦ a
intro a b
exact a
#print and_elim_left
