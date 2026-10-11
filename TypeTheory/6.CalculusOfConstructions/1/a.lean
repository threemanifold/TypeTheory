import TypeTheory.«6.CalculusOfConstructions».«0.Foundation».notation
open LambdaC

-- show that ∀ α : Type, α is legal in λC

def absurdity : Term := .pi "α" (.sort .star) (.var "α")  -- ⊥ ≡ Πα:*.α
#eval toString absurdity

theorem absurdity_legal : [] ⊢ absurdity : .sort .star := by
  unfold absurdity
  apply Judgement.form (Γ := []) (A := .sort .star) (B := .var "α") (s₁ := .box) (s₂ := .star) "α" ?case1 ?case2
  case case1 => exact Judgement.sort
  case case2 =>
    apply Judgement.var (Γ := []) (A := .sort .star) (s := .box) "α" ?caseA ?caseB
    case caseA => exact Judgement.sort
    case caseB => decide
