import TypeTheory.«7.EncodingOfLogic».«0».Defs
import TypeTheory.«7.EncodingOfLogic».«2».a -- double negation axiom
import TypeTheory.«7.EncodingOfLogic».«1».b -- helper

#print dn

theorem item_a : ∀ A B : Prop, negation (A → B) → A := by?
intro A B
intro neg_A2B
apply dn A
intro negA
have h := part_b A B negA
apply neg_A2B h
#print item_a
