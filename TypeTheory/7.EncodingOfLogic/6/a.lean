import TypeTheory.«7.EncodingOfLogic».«0».Defs
import TypeTheory.«7.EncodingOfLogic».«4».Defs
import TypeTheory.«7.EncodingOfLogic».«4».ConjunctionElimLeft

-- constructive logic only, so no DN and no ET

theorem item_a : ∀ A B : Prop, negation A → negation (and_ A B) := by?
  intro A B
  intro negA
  intro a_and_b
  have a : A := and_elim_left A B a_and_b
  exact negA a
  #print item_a
