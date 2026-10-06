import TypeTheory.«7.EncodingOfLogic».«0».Defs
import TypeTheory.«7.EncodingOfLogic».«12».Defs
import TypeTheory.«7.EncodingOfLogic».«12».ExistentialIntro

-- classical logic is allowed

axiom et : ET

theorem item_b : ∀ S : Type, ∀ P : S → Prop,  negation (exists_ S (λ x : S ↦ negation (P x))) → ∀ y : S, P y := by
  intro S P
  intro h
  intro y
  refine et (P y) (P y) ?pos ?neg
  case pos =>
    intro py
    exact py
  case neg =>
    intro not_py
    let t := fun x : S ↦ negation (P x)
    have g := exists_intro S t y not_py
    have abs := h g
    exact abs (P y)
