import TypeTheory.«7.EncodingOfLogic».«0».Defs

theorem part_b : ∀ A B : Prop, negation A → A → B := by?
intro A B
intro negA
intro a
apply negA a
#print part_b
