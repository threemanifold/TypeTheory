import TypeTheory.«7.EncodingOfLogic».«0».Defs
import TypeTheory.«7.EncodingOfLogic».«4».Defs
import TypeTheory.«7.EncodingOfLogic».«4».ConjunctionIntro

--constructive only

theorem item_c : ∀ A B : Prop, negation (and_ A B) → A → negation B := by?
  intro A B
  intro not_a_and_not_b
  intro a b
  have a_and_b := and_intro A B a b
  exact not_a_and_not_b a_and_b
