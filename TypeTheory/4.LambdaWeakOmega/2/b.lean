set_option autoImplicit false

-- α : *, β : * ⊢ (α → β) → α : *

variable (α β : Type)

def K : Type := by?
  refine (?A : Type) → (?B : Type)      -- formation
  case A =>                             -- α → β : *
    refine (?C : Type) → (?D : Type)    -- formation
    case C => exact α
    case D => exact β
  case B => exact α

example : K α β = ((α → β) → α) :=rfl
