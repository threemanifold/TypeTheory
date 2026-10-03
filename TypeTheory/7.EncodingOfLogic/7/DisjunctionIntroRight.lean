import TypeTheory.«7.EncodingOfLogic».«7».Defs
set_option autoImplicit false

theorem or_intro_right : ∀ A B : Prop, B → or_ A B := by?
intro A B b
intro C
intro ac
intro bc
apply bc b

variable (A : Prop) (B : Prop)
#check or_intro_right A B
