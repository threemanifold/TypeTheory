import TypeTheory.«7.EncodingOfLogic».«7».Defs
set_option autoImplicit false

theorem or_intro_left : ∀ A B : Prop, A → or_ A B := by?
intro A B a
intro C
intro ac
intro bc
apply ac a
#print or_intro_left

variable (A : Prop) (B : Prop)
#check or_intro_left A B
