import TypeTheory.«7.EncodingOfLogic».«0».Defs
import TypeTheory.«7.EncodingOfLogic».«1».a

theorem part_d : ∀ A B : Prop, negation (A → B) → negation B := by?
intro A B
intro neg_A2B
intro b
have h := part_a A B b
apply neg_A2B h
#print part_d
