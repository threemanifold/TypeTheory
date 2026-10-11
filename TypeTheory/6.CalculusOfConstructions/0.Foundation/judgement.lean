import TypeTheory.«6.CalculusOfConstructions».«0.Foundation».terms

set_option autoImplicit false

/-! # λC derivation rules

The judgement `Γ ⊢ M : A` as an inductive predicate with one constructor per
derivation rule of Figure 6.1.  A proof of `Γ ⊢ M : A` is literally a
derivation tree: `apply Judgement.form` opens the premises of the (form) rule
as goals, and the tree is complete when every branch ends in `Judgement.sort`.

Only the rules that need no substitution or β-reduction are present:
(sort), (var), (weak) and (form).  The rules (appl), (abst) and (conv) require
substitution and β-conversion on `Term`, which are left for the exercises that
first need them.

The notation `Γ ⊢ M : A` defined here is input only.  Pretty printing, and
the bracket syntax `⟪ … ⟫` for writing terms and judgements the way the book
does, live in `notation.lean`, which is the module the exercises import.

Usage:  `import TypeTheory.«6.CalculusOfConstructions».«0.Foundation».judgement`
        `open LambdaC`
-/

namespace LambdaC

/-- `Judgement Γ M A` is the λC judgement `Γ ⊢ M : A`. -/
inductive Judgement : Context → Term → Term → Prop where
  /-- (sort)   ∅ ⊢ * : □ -/
  | sort :
      Judgement [] (.sort .star) (.sort .box)
  /-- (var)    Γ ⊢ A : s  ⟹  Γ, x:A ⊢ x : A      (x fresh in Γ) -/
  | var {Γ : Context} {A : Term} {s : Sort'} (x : String)
      (hA : Judgement Γ A (.sort s))
      (fresh : x ∉ Γ.dom) :
      Judgement ((x, A) :: Γ) (.var x) A
  /-- (weak)   Γ ⊢ A : B,  Γ ⊢ C : s  ⟹  Γ, x:C ⊢ A : B      (x fresh in Γ) -/
  | weak {Γ : Context} {A B C : Term} {s : Sort'} (x : String)
      (hA : Judgement Γ A B)
      (hC : Judgement Γ C (.sort s))
      (fresh : x ∉ Γ.dom) :
      Judgement ((x, C) :: Γ) A B
  /-- (form)   Γ ⊢ A : s₁,  Γ, x:A ⊢ B : s₂  ⟹  Γ ⊢ Πx:A. B : s₂ -/
  | form {Γ : Context} {A B : Term} {s₁ s₂ : Sort'} (x : String)
      (hA : Judgement Γ A (.sort s₁))
      (hB : Judgement ((x, A) :: Γ) B (.sort s₂)) :
      Judgement Γ (.pi x A B) (.sort s₂)

  /-- (appl) Γ ⊢ M : Πx:A.B-,  Γ ⊢ N : A  ⟹  Γ ⊢ MN : B[x:=N] -/
  | appl {Γ : Context} {M N A B : Term} (x : String)
      (hM : Judgement Γ M (.pi x A B))
      (hN : Judgement Γ N A) :
      Judgement Γ (.app M N) (B.subst x N)

  /-- (abst) Γ, x : A ⊢ M : B,  Γ ⊢ Πx:A.B : s  ⟹ Γ ⊢ λx:A.M : Πx:A.B-/
  | abst {Γ : Context} {M A B : Term} {s : Sort'} (x : String)
      (hPi : Judgement Γ (.pi x A B) (.sort s))
      (hM : Judgement ((x, A) :: Γ) M B) :
      Judgement Γ (.lam x A M) (.pi x A B)

#check Judgement
#check Judgement [] (.sort .star) (.sort .box)
#check Judgement.sort

/-- `Γ ⊢ M : A` reads as `Judgement Γ M A`.  Written as `syntax` + `macro_rules`
rather than `notation` so that no pretty printer is generated here; the
printer in `notation.lean` knows how to display literal contexts. -/
syntax:50 term:51 " ⊢ " term:51 " : " term:51 : term
macro_rules
  | `($Γ ⊢ $M : $A) => `(Judgement $Γ $M $A)

end LambdaC
