import TypeTheory.«7.EncodingOfLogic».«0».Defs
import TypeTheory.«7.EncodingOfLogic».«3».a


-- Classical Logic is allowed, i.e. dn : DN and et : ET

-- Prove (¬B => ¬ A) => (A => B)

theorem implication_negation_2 : DN → ∀ A B : Prop, (negation B → negation A) → A → B := by?
intro dn A B
intro negB2negA
intro a
apply dn B
intro negB
exact negB2negA negB a
