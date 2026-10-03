import TypeTheory.«7.EncodingOfLogic».«0».Defs

-- Excluded third implies double negation elimination

theorem et_implies_dn : ET → DN := by?
intro et
intro α
intro neg_neg_α
-- apply et α α
refine et α α ?pos ?neg
case pos =>
  exact λ a : α ↦ a
case neg =>
  intro neg_α
  apply neg_neg_α neg_α

#print et_implies_dn

variable (et : ET) (α : Prop)
#check et_implies_dn et α
