import TypeTheory.«7.EncodingOfLogic».«12».Defs

theorem exists_intro : ∀ S : Type, ∀ P : S → Prop, ∀ s : S, P s → exists_ S P := by
  intro S
  intro P
  intro s
  intro Ps
  intro α
  intro h
  exact h s Ps
  #print exists_intro
