import TypeTheory.«7.EncodingOfLogic».«7».Defs
import TypeTheory.«7.EncodingOfLogic».«7».DisjunctionIntroLeft

theorem item_b : ∀ S : Type, ∀ P Q : S → Prop, (∀ x : S, P x) → ∀ y : S, or_ (P y) (Q y) := by
  intro S P Q
  intro h
  intro y
  apply or_intro_left (P y) (Q y)
  exact h y
