set_option autoImplicit false

/-! # ∅ ⊢ (* → *) → * : □, in tactic mode

Dictionary:  `*` is `Type`, `□` is `Type 1`.
A goal `⊢ Type 1` reads "find a kind K with ∅ ⊢ K : □".

Rules read backwards:
  (form)  ⊢ Type 1   ⇒   `refine (?A : Type 1) → (?B : Type 1)`
                          two new goals, one per premise, same sort □
  (sort)  ⊢ Type 1   ⇒   `exact Type`        the axiom * : □

Each `case` block is one premise of the (form) step above it; nesting the
blocks reproduces the derivation tree.  Keep a `sorry` in every unfinished
branch, and when none is left, `by?` prints the kind you built.
-/

def K : Type 1 := by?                         -- ∅ ⊢ (* → *) → * : □
  refine (?A : Type 1) → (?B : Type 1)        -- formation
  case A =>                                   -- ∅ ⊢ * → * : □
    refine (?C : Type 1) → (?D : Type 1)      -- formation
    case C => exact Type                      -- sort
    case D => exact Type                      -- sort
  case B => exact Type                        -- sort : ∅ ⊢ * : □

example : K = ((Type → Type) → Type) :=rfl
