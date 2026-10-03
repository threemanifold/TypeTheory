variable (A : Prop) (B : Prop) (a : A) (b : B)

include a b in
theorem and_intro : ∀ C : Prop, (A → B → C) → C := by?
intro C
intro (z : A → B → C)
apply z a
exact b
#check and_intro A B a b

#print and_intro
