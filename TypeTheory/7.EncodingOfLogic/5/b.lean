import TypeTheory.«7.EncodingOfLogic».«0».Defs
import TypeTheory.«7.EncodingOfLogic».«2».a -- double negation axiom
import TypeTheory.«7.EncodingOfLogic».«1».d -- helper
import TypeTheory.«7.EncodingOfLogic».«4».Defs -- and definition
import TypeTheory.«7.EncodingOfLogic».«5».a --helper
import TypeTheory.«7.EncodingOfLogic».«4».ConjunctionIntro

#print dn
#print and_
#print part_d

theorem item_b : ∀ A B : Prop, negation (A → B) → and_ A (negation B) := by?
intro A B
intro neg_A2B
have negB := part_d A B neg_A2B
have a := item_a A B neg_A2B
exact and_intro A (negation B) a negB
#print item_b
