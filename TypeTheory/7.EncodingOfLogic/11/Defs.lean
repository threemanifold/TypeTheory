namespace Ex11

axiom S : Type
axiom P : S → Prop
axiom Q : S → Prop
axiom y : ∀ α : Prop, (∀ x : S, P x → α) → α
axiom z : ∀ x : S, P x → Q x
axiom x : S

end Ex11
