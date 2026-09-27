import TypeTheory.«3.LambdaTwo».«0.Foundation».derivations
open Lambda2

def absurdity : Ty := .pi "α" (.var "α")
#eval isType [] absurdity -- proves that ⊥ ≡ Πα:*.α is legal in λ2 (a)

def Γ : Context := [.tyVar "β", .tmVar "x" absurdity]
#eval isContext Γ -- check Γ is a proper λ2 context.

section InhabitantOfAbsurdity
variable (β : Type) (x : ∀ α : Type, α)

--

def M : β := by?
exact x β -- an inhabitant of β (b)

--

#check (x (β → β) : β → β)
#check (λ _ : β ↦ x β : β → β)
#check (λ _ : β ↦ x (β → β) (x β))

/- Three inhabitants of β → β. These terms are not beta-convertible because by they are all in β-normal form and
by Church-Rosser theorem, terms in β-normal form are convertible only if they are
identical up to renaming of bound variables (c)-/

--

local notation "N₁" => λ f : β → β → β ↦ f (x β) (x β)
local notation "N₂" => x (( β → β → β) → β)

-- Type of N₁

example := (N₁ : _)
example := (N₁ : (β → β → β) → _)
  section TypeofTarget
  variable (f : β → β → β)
  #check (x β : β)
  #check (f (x β) : β → β)
  #check (f (x β) (x β) : β)
  end TypeofTarget
example := (N₁ : (β → β → β) → β)

-- Type of N₂
#check (N₂ : _)
#check (N₂ : (β → β → β) → β) -- N₁ and N₂ have same types (d)
