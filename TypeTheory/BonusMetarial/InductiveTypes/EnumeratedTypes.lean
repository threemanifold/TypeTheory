inductive Weekday where
  | sunday : Weekday
  | monday : Weekday
  | tuesday : Weekday
  | wednesday : Weekday
  | thursday : Weekday
  | friday : Weekday
  | saturday : Weekday

#check Weekday
#check Weekday.sunday

open Weekday
#check sunday

#check Weekday.rec


noncomputable def numberOfDay (d : Weekday) : Nat :=
  Weekday.recOn d 1 2 3 4 5 6 7

#check numberOfDay tuesday
#reduce numberOfDay tuesday

def numberOfDay_2 (d : Weekday) : Nat :=
  Weekday.casesOn d 1 2 3 4 5 6 7

#reduce numberOfDay_2 thursday
#eval numberOfDay_2 friday

def numberOfDay_3 (d : Weekday) : Nat :=
  match d with
  | sunday => 1
  | monday => 2
  | tuesday => 3
  | wednesday => 4
  | thursday => 5
  | friday => 6
  | saturday => 7

#eval numberOfDay_3 saturday

set_option pp.all true
#print numberOfDay_3
#print numberOfDay_3.match_1
#print Weekday.casesOn
#print Weekday.rec
#check Weekday.rec

#eval tuesday

def next (d : Weekday) : Weekday :=
  match d with
  | sunday => monday
  | monday => tuesday
  | tuesday => wednesday
  | wednesday => thursday
  | thursday => friday
  | friday => saturday
  | saturday => sunday

def previous (d : Weekday) : Weekday :=
  match d with
  | sunday => saturday
  | monday => sunday
  | tuesday => monday
  | wednesday => tuesday
  | thursday => wednesday
  | friday => thursday
  | saturday => friday

#eval next (next saturday)
#reduce next (previous sunday)

example : next (previous tuesday) = tuesday := rfl

theorem next_previous (d : Weekday) : next (previous d) = d := by
  match d with
  | sunday => rfl
  | monday => rfl
  | tuesday => rfl
  | wednesday => rfl
  | thursday => rfl
  | friday => rfl
  | saturday => rfl

theorem next_previous_2 (d : Weekday) : next (previous d) = d := by
  cases d <;> rfl

namespace hidden

inductive Bool where
  | false : Bool
  | true : Bool

#check Bool

def and (a b : Bool) : Bool :=
  match a with
  | .true => b
  | .false => .false

def or (a b : Bool) : Bool :=
  match a with
  | .true => .true
  | .false => b

def not (a : Bool) : Bool :=
  match a with
  | .false => .true
  | .true => .false

theorem not_a_and_b (a b : Bool) : not (and a b) = or (not a) (not b) := by
  cases a
  case false =>
    rw [and]
    rw [not]
    rw [or]
  case true =>
    rw [and]
    rw [not]
    rw [or]

end hidden
