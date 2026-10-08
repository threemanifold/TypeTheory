import TypeTheory.«7.EncodingOfLogic».«14».Defs
import TypeTheory.«7.EncodingOfLogic».«12».Defs
import TypeTheory.«7.EncodingOfLogic».«12».ExistentialElim
import TypeTheory.«7.EncodingOfLogic».«12».ExistentialIntro
import TypeTheory.«7.EncodingOfLogic».«4».ConjunctionElimLeft

theorem item_c : (exists_ S λ x : S ↦ and_ (P x) (Q x)) → exists_ S P := by
  -- just follow the M
  intro u
  intro α
  intro ν
  apply u α
  intro y
  intro ω
  apply ν y
  apply ω (P y)
  intro s
  intro _t
  exact s
  #print item_c
