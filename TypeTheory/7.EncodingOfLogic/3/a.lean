import TypeTheory.«7.EncodingOfLogic».«0».Defs

-- Classical Logic is allowed, but not necessary

-- Prove (A => B) => (¬B => ¬ A)

theorem implication_negation : ∀ A B : Prop, (A → B) → (negation B → negation A) := by?
intro A B
intro A2B
intro negB
intro a
exact negB (A2B a)

#print implication_negation
