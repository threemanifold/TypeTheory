def and_(A : Prop) (B : Prop) : Prop := ∀ C : Prop, (A → B → C) → C
