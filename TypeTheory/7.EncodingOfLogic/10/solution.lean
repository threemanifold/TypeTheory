import TypeTheory.«7.EncodingOfLogic».«4».Defs
import TypeTheory.«7.EncodingOfLogic».«4».ConjunctionIntro

theorem long_weird_statement : ∀ S : Type, ∀ P Q R : S → Prop,
(∀ x : S, P x → Q x) → (∀ y : S, P y → R y) → (∀ z : S, P z → and_ (Q z) (R z)) := by
  intro S P Q R
  intro h
  intro g
  intro z
  intro pz
  apply and_intro (Q z) (R z) ?qz ?rz
  case qz =>
    exact h z pz
  case rz =>
    exact g z pz
