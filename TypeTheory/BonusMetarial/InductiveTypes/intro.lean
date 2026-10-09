inductive MyNat where
  | zero : MyNat
  | succ : MyNat → MyNat

def double : MyNat → MyNat
  | .zero => .zero
  | .succ n => .succ (.succ (double n))

#eval double MyNat.zero.succ.succ.succ

noncomputable def doubleViaRec (n : MyNat) : MyNat :=
  MyNat.rec (motive := fun _ => MyNat) .zero (fun (_n : MyNat) (result : MyNat) => .succ (.succ result)) n

theorem myInduction
    (P : MyNat → Prop)
    (base : P .zero)
    (step : (n : MyNat) → P n → P (.succ n))
    (n : MyNat) : P n :=
  MyNat.rec (motive := fun n => P n)  base step n
  #print myInduction
  #check @myInduction

def myAdd : MyNat → MyNat → MyNat
  | .zero, m => m
  | .succ n, m => .succ (myAdd n m)

theorem add_zero (n : MyNat) : myAdd n MyNat.zero = n := by
  let P : MyNat → Prop := fun n : MyNat => myAdd n MyNat.zero = n
  apply myInduction P ?base ?step n
  case base =>
    unfold P
    rw [myAdd]
  case step =>
    intro k
    intro h
    unfold P
    rw [myAdd]
    unfold P at h
    rw [h]

theorem add_zero_2 (n : MyNat) : myAdd n .zero = n := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [myAdd, h]

inductive MyList (A : Type) where
  | nil : MyList A
  | cons : A → MyList A → MyList A

#check @MyList
#check Type → Type
