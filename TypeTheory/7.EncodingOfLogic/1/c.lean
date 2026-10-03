import TypeTheory.«7.EncodingOfLogic».«0».Defs

theorem part_c : ∀ A B : Prop, (A → negation B) → ((A → B) → negation A) := by?
intro A B
intro A2negB
intro A2B
intro a
exact (A2negB a) (A2B a)
#print part_c
