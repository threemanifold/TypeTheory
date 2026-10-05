import TypeTheory.«7.EncodingOfLogic».«0».Defs
import TypeTheory.«7.EncodingOfLogic».«7».Defs
import TypeTheory.«7.EncodingOfLogic».«4».Defs
import TypeTheory.«7.EncodingOfLogic».«7».DisjunctionElim

-- cosntructive only

theorem item_c : ∀ A B : Prop, and_ (negation A) (negation B) → negation (or_ A B) := by
  intro A B
  intro h
  intro a_or_b
  apply h
  intro not_a
  intro not_b
  exact or_elim A B absurdity a_or_b not_a not_b
