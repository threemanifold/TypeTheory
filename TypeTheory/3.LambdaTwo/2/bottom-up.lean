set_option autoImplicit false

-- Show that function composition is legal.
def M := λ α : Type ↦ λ β : Type ↦ λ γ : Type ↦ λ f : α → β ↦ λ g : β -> γ ↦ λ x : α ↦ g (f x)
#check (M)

section Types
-- Γ ≡ α : *, β : *, γ : *, f ; α → β, g : β → γ, x : α
variable (α β γ : Type)
  section Functions
    variable (f : α → β) (g : β → γ)
      section Argument
        variable (x : α)
        #check (x : α)
        #check (f : α → β)
        #check (g : β → γ)
        #check (f x : β)
        #check (g (f x) : γ)
      end Argument
  #check (λ x : α ↦ g (f x) : α → γ)
  #check (λ g : β → γ ↦ λ x : α ↦ g (f x) : (β → γ ) → α → γ)
  #check (λ f : α → β ↦ λ g : β → γ ↦ λ x : α ↦ g (f x) : (α → β) → (β → γ ) → α → γ)
  end Functions
  #check (λ γ : Type ↦ λ f : α → β ↦ λ g : β → γ ↦ λ x : α ↦ g (f x) : ∀ γ : Type, (α → β) → (β → γ ) → α → γ)
  #check (λ β : Type ↦ λ γ : Type ↦ λ f : α → β ↦ λ g : β → γ ↦ λ x : α ↦ g (f x) : ∀ β γ : Type, (α → β) → (β → γ ) → α → γ)
  #check (λ α : Type ↦ λ β : Type ↦ λ γ : Type ↦ λ f : α → β ↦ λ g : β → γ ↦ λ x : α ↦ g (f x) : ∀ α β γ : Type, (α → β) → (β → γ ) → α → γ)
end Types
