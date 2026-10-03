import TypeTheory.«7.EncodingOfLogic».«0».Defs
theorem db_implies_et : DN → ET := by?
intro dn
intro α β
intro a2b
intro nota2b
apply dn β
intro notb
apply notb
refine nota2b ?nota
exact λ a : α ↦ notb (a2b a)

#print db_implies_et

variable (dn : DN) (α : Prop)
#check db_implies_et dn α
