variable (A : Prop) (B : Prop) (a : A) (b : B)

include a b in
theorem M : ∀ C : Prop, (A → B → C) → C := by?
intro C
intro (z : A → B → C)
apply z a
exact b
#check M A B a b

#print M
