namespace Hidden

inductive Prod (α : Type u) (β : Type v) where
  | mk : α → β → Prod α β

inductive Sum (α : Type u) (β : Type v) where
  | inl : α → Sum α β
  | inr : β → Sum α β


inductive Sigma {α : Type u} (β : α → Type v) where
  | mk : (a : α) → β a → Sigma β

inductive Option (α : Type u) where
  | none : Option α
  | some : α → Option α

inductive Inhabited (α : Type u) where
  | mk : α → Inhabited α

end Hidden

namespace Hidden2

structure Prod (α : Type u) (β : Type v) where
  mk ::
  fst : α
  snd : β

structure Color where
  red: Nat
  green : Nat
  blue : Nat
deriving Repr

def yellow := Color.mk 255 255 0
#eval yellow
#eval Color.red yellow

end Hidden2
