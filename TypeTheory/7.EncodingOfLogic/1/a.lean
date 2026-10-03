theorem part_a : ∀ A B : Prop, B → A → B := by?
intro A B
intro b
exact λ a : A ↦ b
#print part_a

variable (A : Prop) (B : Prop)
#check part_a A B
