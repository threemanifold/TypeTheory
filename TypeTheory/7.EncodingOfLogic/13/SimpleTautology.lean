import TypeTheory.«7.EncodingOfLogic».«12».Defs
import TypeTheory.«7.EncodingOfLogic».«12».ExistentialIntro
import TypeTheory.«7.EncodingOfLogic».«12».ExistentialElim

-- constructive only

theorem simple_tautology : ∀ S : Type, ∀ P Q : S → Prop, exists_ S P → (∀ y : S, P y → Q y) → exists_ S Q := by
  intro S P Q
  intro px
  intro h
  apply exists_elim (exists_ S Q) S P px
  intro x
  intro px'
  have qx : Q x := by
    exact h x px'
  apply exists_intro S Q x qx
