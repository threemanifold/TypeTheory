import TypeTheory.«7.EncodingOfLogic».«0».Defs
import TypeTheory.«7.EncodingOfLogic».«4».Defs

-- constructive only

theorem item_a : ∀ S : Type, ∀ P Q R : S → Prop, ∀ x : S, negation (P x) → P x → and_ (Q x) (R x) := by
  intro  S P Q R x not_px px
  apply not_px px
