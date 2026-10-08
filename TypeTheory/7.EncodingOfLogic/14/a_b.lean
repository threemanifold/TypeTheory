import TypeTheory.«7.EncodingOfLogic».«14».Defs
set_option linter.defProp false


-- type of M in steps

example := (M : _)
example := (M : (exists_ S λ x : S ↦ and_ (P x) (Q x)) → _)
example := (M : (exists_ S λ x : S ↦ and_ (P x) (Q x)) → ∀ α : Prop, _)
example := (M : (exists_ S λ x : S ↦ and_ (P x) (Q x)) → ∀ α : Prop, ∀ ν : (∀ x : S, P x → α), _)
example := (M : (exists_ S λ x : S ↦ and_ (P x) (Q x)) → ∀ α : Prop, ∀ ν : (∀ x : S, P x → α), _)

variable (u : exists_ S λ x : S ↦ and_ (P x) (Q x)) (α : Prop)
#check u α
-- by application, u α can only give sth of type α, we need to check argument to u α has the correct type
variable (ν : (∀ x : S, P x → α)) -- these variables need below

example := (λ y : S ↦ λ ω : and_ (P y) (Q y) ↦ ν y (ω (P y) (λ s : P y ↦ λ _t : Q y ↦ s)) : _) -- the argument to u α, call it G
example := (λ y : S ↦ λ ω : and_ (P y) (Q y) ↦ ν y (ω (P y) (λ s : P y ↦ λ _t : Q y ↦ s)) : ∀ y : S, _)
example := (λ y : S ↦ λ ω : and_ (P y) (Q y) ↦ ν y (ω (P y) (λ s : P y ↦ λ _t : Q y ↦ s)) : ∀ y : S, ∀ ω : and_ (P y) (Q y), _)
example := (λ y : S ↦ λ ω : and_ (P y) (Q y) ↦ ν y (ω (P y) (λ s : P y ↦ λ _t : Q y ↦ s)) : ∀ y : S, ∀ ω : and_ (P y) (Q y), _)

variable (y : S) (ω : and_ (P y) (Q y))
#check ν y
#check ω (P y)

--checking the type of argument to ω ( P y)

example := ((λ s : P y ↦ λ t : Q y ↦ s) : _ )
example := ((λ s : P y ↦ λ t : Q y ↦ s) : P y → _)
example := ((λ s : P y ↦ λ t : Q y ↦ s) : P y → Q y → _)
example := ((λ s : P y ↦ λ t : Q y ↦ s) : P y → Q y → P y)
example := ((λ s : P y ↦ λ _t : Q y ↦ s) : P y → Q y → P y) --remove unused reference to t

-- since the expression above has P y → Q y → P y, it can be fed to ω (P y)
#check ω (P y) ((λ s : P y ↦ λ _t : Q y ↦ s))
-- the epression above has type P y, which means it can be fed to ν y
#check ν y (ω (P y) ((λ s : P y ↦ λ _t : Q y ↦ s)))
-- the expresion above has type α, so we can fill in the missing spot in G with α
example := (λ y : S ↦ λ ω : and_ (P y) (Q y) ↦ ν y (ω (P y) (λ s : P y ↦ λ _t : Q y ↦ s)) : ∀ y : S, ∀ ω : and_ (P y) (Q y), _) -- This is G
example := (λ y : S ↦ λ ω : and_ (P y) (Q y) ↦ ν y (ω (P y) (λ s : P y ↦ λ _t : Q y ↦ s)) : ∀ y : S, ∀ ω : and_ (P y) (Q y), α) -- ω is not used, so replace pi type with arrow
example := (λ y : S ↦ λ ω : and_ (P y) (Q y) ↦ ν y (ω (P y) (λ s : P y ↦ λ _t : Q y ↦ s)) : ∀ y : S, and_ (P y) (Q y) → α) -- G has the correct type to feed u α

#check u α (λ y : S ↦ λ ω : and_ (P y) (Q y) ↦ ν y (ω (P y) (λ s : P y ↦ λ _t : Q y ↦ s))) -- u α G makes sense and has type α as expected, we can fill the gap in M


example := (M : (exists_ S λ x : S ↦ and_ (P x) (Q x)) → ∀ α : Prop, ∀ ν : (∀ x : S, P x → α), _)
example := (M : (exists_ S λ x : S ↦ and_ (P x) (Q x)) → ∀ α : Prop, ∀ ν : (∀ x : S, P x → α), α) -- ν is not referred to, so pi type can be replaced by arrow
example := (M : (exists_ S λ x : S ↦ and_ (P x) (Q x)) → ∀ α : Prop, (∀ x : S, P x → α) → α) -- The right hand side say ∃ x ∈ S s.t. P(x)

example : exists_ S P = ∀ α : Prop, (∀ x : S, P x → α) → α := rfl

example := (M : (exists_ S λ x : S ↦ and_ (P x) (Q x)) → exists_ S P)

/- so N is the tautology which says if there exists x ∈ S s.t. P x and Q x hold then there exists x ∈ S s.t. P x holds.
M is the proof of this tautology (b) -/
