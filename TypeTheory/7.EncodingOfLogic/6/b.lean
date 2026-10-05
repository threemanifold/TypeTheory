import TypeTheory.«7.EncodingOfLogic».«0».Defs
import TypeTheory.«7.EncodingOfLogic».«4».Defs
import TypeTheory.«7.EncodingOfLogic».«4».ConjunctionElimLeft
import TypeTheory.«7.EncodingOfLogic».«4».ConjunctionElimRight

-- constructive only

theorem item_b : ∀ A : Prop, negation (and_ A (negation A)) := by
  intro A
  intro a_not_a
  have a := and_elim_left A (negation A) a_not_a
  have not_a := and_elim_right A (negation A) a_not_a
  exact not_a a
