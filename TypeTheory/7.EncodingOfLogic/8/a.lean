import TypeTheory.«7.EncodingOfLogic».«7».Defs
import TypeTheory.«7.EncodingOfLogic».«7».DisjunctionElim

theorem item_a : ∀ A B : Prop, or_ A B → or_ B A := by
  intro A B
  intro a_or_b
  intro C
  intro bc
  intro ac
  exact a_or_b C ac bc
  #print item_a
