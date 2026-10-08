import TypeTheory.«7.EncodingOfLogic».«12».Defs
import TypeTheory.«7.EncodingOfLogic».«4».Defs
set_option linter.defProp false

axiom S : Type
axiom P : S → Prop
axiom Q : S → Prop

def M := λ u : (exists_ S λ x : S ↦ and_ (P x) (Q x)) ↦ λ α : Prop ↦ λ ν : (∀ x : S, (P x → α)) ↦ u α (λ y : S ↦ λ ω : and_ (P y) (Q y) ↦ ν y (ω (P y) (λ s : P y ↦ λ _t : Q y ↦ s)))

#check (M)
