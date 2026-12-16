/-! A Lean kernel check of the 5 x 7 tables, with unsigned coordinates
offset by 2 for the first axis and by 3 for the second. -/

namespace A60.Folded

def dist (a b : Nat) := (a-b)+(b-a)
def entry (symmetric : Bool) (x y : Nat) : Nat :=
  dist (x+y) 5 + (if symmetric then dist (x+y) 5 else dist (x+3) (y+2))

def entries (symmetric : Bool) (x c d e : Nat) : Nat :=
  entry symmetric x c + entry symmetric x d + entry symmetric x e

def size (sym : Bool) (a b c d e : Nat) : Nat :=
  dist a 2 + dist b 2 + dist c 3 + dist d 3 + dist e 3 +
    entries sym a c d e + entries sym b c d e

def pairOK (sym : Bool) (x y : Nat) : Bool :=
  dist (x+y) 5 ≤ 1 && (sym || dist (x+3) (y+2) ≤ 1)

def unitOK (sym : Bool) (a b c d e : Nat) : Bool :=
  dist a 2 ≤ 1 && dist b 2 ≤ 1 && dist c 3 ≤ 1 && dist d 3 ≤ 1 && dist e 3 ≤ 1 &&
  pairOK sym a c && pairOK sym a d && pairOK sym a e &&
  pairOK sym b c && pairOK sym b d && pairOK sym b e

/-- Zero is ignored, weights greater than ten are dropped and 11 signals
    a forbidden non-unit entry below weight ten. -/
def record (sym : Bool) (a b c d e : Nat) : List Nat :=
  let k := size sym a b c d e
  if k == 0 || k > 10 then []
  else if k == 10 || unitOK sym a b c d e then [k] else [11]

def table (sym : Bool) : List Nat :=
  (List.range 5).flatMap fun a =>
  (List.range 5).flatMap fun b =>
  (List.range 7).flatMap fun c =>
  (List.range 7).flatMap fun d =>
  (List.range 7).flatMap fun e => record sym a b c d e

def histogram (t : List Nat) :=
  (t.length, t.count 5, t.count 7, t.count 8, t.count 9, t.count 10, t.all fun n => n == 5 || (7 ≤ n && n ≤ 10))

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem sym_counts : histogram (table true) = (72,8,4,18,12,30,true) := by decide +kernel
theorem skew_counts : histogram (table false) = (52,6,4,0,0,42,true) := by decide +kernel

/-- Here each of the five coordinates has offset 2. Adding one to
    the off-axis entries accounts for subtracting a unit at the origin. -/
def reprSize (a b c d e : Nat) : Nat :=
  dist a 2 + dist b 2 + dist c 2 + dist d 2 + dist e 2 +
    2 * (dist (a+c) 3 + dist (a+d) 3 + dist (a+e) 3 +
         dist (b+c) 3 + dist (b+d) 3 + dist (b+e) 3)

def reps : List (Nat × Nat × Nat × Nat × Nat) :=
  (List.range 3).flatMap fun a =>
  (List.range 3).flatMap fun b =>
  (List.range 4).flatMap fun c =>
  (List.range 4).flatMap fun d =>
  (List.range 4).flatMap fun e =>
    if reprSize a b c d e ≤ 5 then [(a,b,c,d,e)] else []

theorem repr_table : reps = [(1,1,2,2,2), (2,2,1,1,1)] := by decide +kernel

end A60.Folded
