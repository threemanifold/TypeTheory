import TypeTheory.«7.EncodingOfLogic».«2».a

#print dn

theorem weird_tautology : ∀ A : Prop, (negation A → A) → A := by?
intro A
intro negA2A
apply dn A
intro negA
exact negA (negA2A negA)
