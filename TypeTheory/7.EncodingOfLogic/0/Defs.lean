def absurdity := ∀ α : Prop, α
def negation(α : Prop) := α → absurdity
def ET := ∀ α β : Prop, (α → β) → (negation α → β) → β -- α ∨ ¬α
def DN := ∀ α : Prop, negation (negation α) → α
#check absurdity
#check negation
#check ET
#check DN

#check (∀ a : Type, a) -- This behaves differently than absurdity
