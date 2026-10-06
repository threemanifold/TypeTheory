def exists_ (S : Type) (P : S → Prop) : Prop := ∀ α : Prop, (∀ x : S, P x → α) → α
