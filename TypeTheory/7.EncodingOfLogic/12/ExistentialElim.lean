import TypeTheory.«7.EncodingOfLogic».«12».Defs

theorem exists_elim :∀ A : Prop, ∀ S : Type, ∀ P : S → Prop, exists_ S P → (∀ x : S, P x → A) → A := by
  intro A S P
  intro h
  intro g
  apply h A
  exact g
