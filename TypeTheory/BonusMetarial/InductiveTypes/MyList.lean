import TypeTheory.BonusMetarial.InductiveTypes.MyNat

inductive MyList (A : Type) where
  | nil : MyList A
  | cons : A → MyList A → MyList A

#check @MyList
#check Type → Type


def one : MyList MyNat := MyList.cons MyNat.zero MyList.nil
#check one
def two : MyList MyNat := MyList.cons (MyNat.succ MyNat.zero) one
#check two

noncomputable def myLength {A : Type} (xs : MyList A) : MyNat :=
  MyList.rec (motive := fun _ => MyNat)
  .zero
  (fun (_head : A) (_tail : MyList A) (result : MyNat) => .succ result) xs

def myLength_2 {A : Type} : MyList A →  MyNat
  | .nil => .zero
  | .cons _head tail => .succ (myLength_2 tail)

#eval myLength_2 one
#eval myLength_2 two
