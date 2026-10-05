import TypeTheory.«7.EncodingOfLogic».«0».Defs
import TypeTheory.«7.EncodingOfLogic».«7».Defs
import TypeTheory.«7.EncodingOfLogic».«4».Defs
import TypeTheory.«7.EncodingOfLogic».«4».ConjunctionIntro
import TypeTheory.«7.EncodingOfLogic».«7».DisjunctionIntroLeft
import TypeTheory.«7.EncodingOfLogic».«7».DisjunctionIntroRight

-- constructive logic

theorem item_b : ∀ A B : Prop, negation (or_ A B) → and_ (negation A) (negation B) := by
  intro A B
  intro not_a_or_b
  intro C
  intro h
  have not_a : negation A := by
    intro a
    have a_or_b := or_intro_left A B a
    exact not_a_or_b a_or_b
  have not_b : negation B := by
    intro b
    have a_or_b := or_intro_right A B b
    exact not_a_or_b a_or_b
  exact h not_a not_b
