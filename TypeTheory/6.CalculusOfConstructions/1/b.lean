import TypeTheory.«6.CalculusOfConstructions».«0.Foundation».notation
import TypeTheory.«6.CalculusOfConstructions».«0.Foundation».terms
import TypeTheory.«6.CalculusOfConstructions».«1».a

open LambdaC

theorem abs_implies_abs : ∃ A, Judgement [] (Term.pi "x" absurdity absurdity) A:= by
  constructor
  case h =>
    apply @Judgement.form [] absurdity absurdity ?s₁ .star "x"
    case hA =>
      exact absurdity_legal
    case hB =>
      apply @Judgement.weak [] absurdity (.sort .star) absurdity .star "x"
      · exact absurdity_legal
      · exact absurdity_legal
      . decide
