import Mathlib.Tactic

/-!
The small integer budgets on pages 7 and 8. Following the proof pattern in
FromAxioms.LeadingOperators, extract parity and charge conditions before
using integer linear arithmetic.
-/
namespace A60.Short

/-- A prime whose outer pairs and central slice fit in ten slots. -/
theorem active_prime {p : ℕ} (hp : p.Prime) (hl : 11 ≤ p) (hb : p/2+1 ≤ 10) :
    p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
  have hu : p ≤ 19 := by omega
  interval_cases p <;> first | omega | norm_num at hp

/-- A five-axis or seven-axis center, plus disjoint changes of cost at
    least three. -/
theorem active_ordinary {p c k e : ℕ} (hp : p.Prime) (hl : 11 ≤ p)
    (hc : c = 2 ∨ c = 3) (hk : 3*k ≤ e) (hn : k = 0 → e = 0)
    (hb : p/2 + c + e ≤ 10) :
    (k = 0 ∧ e = 0 ∧ ((p = 11 ∨ p = 13) ∨ (p = 17 ∧ c = 2))) ∨
    (p = 11 ∧ c = 2 ∧ k = 1 ∧ e = 3) := by
  have h := active_prime hp hl (by omega)
  omega

/-- For a marked triple shifted by h, the new norm is one plus the
    usual three-line weight minus two whenever the mark cancels. -/
theorem marked_cost (h : ℤ) :
    |1+h| + 2*|h| = 1 + 3*|h| - (if h < 0 then 2 else 0) := by
  split
  · rw [abs_of_nonpos (show 1+h ≤ 0 by omega), abs_of_neg (show h < 0 by omega)]
    omega
  · rw [abs_of_nonneg (show 0 ≤ 1+h by omega), abs_of_nonneg (show 0 ≤ h by omega)]
    omega

/-- r and a are total negative multiplicities on marked and unmarked
    triples. k counts the negatively shifted marked triples and b is
    total positive multiplicity on all triples. -/
theorem triple_cases {p : ℕ} {r k a b : ℤ} (hp : p.Prime) (hl : 11 ≤ p)
    (hk : 0 ≤ k) (hr : k ≤ r) (hn : k = 0 → r = 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcost : ((p/2 : ℕ) : ℤ) + 1 + 3*(r+a+b) - 2*k ≤ 10)
    (hcharge : let z := ((p/2 : ℕ) : ℤ) - 1 + 3*(b-r-a)
               z = -2 ∨ z = 0 ∨ z = 2) :
    b = 0 ∧
      ((p = 11 ∧ ((r = 2 ∧ k = 2 ∧ a = 0) ∨ (r = 2 ∧ k = 1 ∧ a = 0) ∨
                      (r = 1 ∧ k = 1 ∧ a = 1))) ∨
       (p = 13 ∧ ((r = 1 ∧ k = 1 ∧ a = 0) ∨ (r = 0 ∧ k = 0 ∧ a = 1)))) := by
  have h := active_prime hp hl (by omega)
  dsimp only at hcharge
  omega

end A60.Short


/-! Deriving the aggregate constraints directly from the triple entries. -/
namespace A60.Short

variable {ι : Type*} [Fintype ι] (mark : ι → Prop) [DecidablePred mark] (h : ι → ℤ)

def negMarked : ℤ := ∑ i, if mark i then max (-h i) 0 else 0
def hits : ℤ := ∑ i, if mark i ∧ h i < 0 then 1 else 0
def external : ℤ := ∑ i, if mark i then 0 else max (-h i) 0
def positives (h : ι → ℤ) : ℤ := ∑ i, max (h i) 0
def excess : ℤ := ∑ i, if mark i then |1+h i| + 2*|h i| - 1 else 3*|h i|

theorem charge_sum :
    (∑ i, h i) = positives h - negMarked mark h - external mark h := by
  unfold positives negMarked external
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by split <;> omega

theorem cost_sum : excess mark h =
    3*(negMarked mark h + external mark h + positives h) - 2*hits mark h := by
  unfold excess negMarked external positives hits
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : mark i
  · simp only [hi, if_true, true_and, marked_cost]
    rcases le_or_gt 0 (h i) with he | he
    · rw [abs_of_nonneg he, if_neg (by omega)]
      omega
    · rw [abs_of_neg he, if_pos he]
      omega
  · simp only [hi, if_false, false_and]
    rcases le_or_gt 0 (h i) with he | he
    · rw [abs_of_nonneg he]
      omega
    · rw [abs_of_neg he]
      omega

theorem support_bounds :
    0 ≤ hits mark h ∧ hits mark h ≤ negMarked mark h ∧
    (hits mark h = 0 → negMarked mark h = 0) ∧
    0 ≤ external mark h ∧ 0 ≤ positives h := by
  classical
  unfold hits negMarked external positives
  have hu (i : ι) : 0 ≤ (if mark i ∧ h i < 0 then (1:ℤ) else 0) := by split <;> omega
  refine ⟨Finset.sum_nonneg (fun i _ => hu i), Finset.sum_le_sum ?_, ?_,
    Finset.sum_nonneg ?_, Finset.sum_nonneg ?_⟩
  · intro i _
    by_cases hv : mark i <;> simp only [hv, true_and, false_and, if_true, if_false] <;> omega
  · intro he
    refine Finset.sum_eq_zero fun i hi => ?_
    have hv := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hu i)).mp he i hi
    by_cases hi' : mark i
    · simp only [hi', true_and, if_true] at hv ⊢
      split at hv <;> omega
    · simp [hi']
  · intro i _
    split <;> omega
  · intro i _
    omega

end A60.Short

namespace A60.Short
variable {ι : Type*} [Fintype ι] (mark : ι → Prop) [DecidablePred mark] (h : ι → ℤ)

theorem exceptional_weights {p : ℕ} (hp : p.Prime) (hl : 11 ≤ p)
    (hc : ((p/2 : ℕ) : ℤ) + 1 + excess mark h ≤ 10)
    (hz : let z := ((p/2 : ℕ) : ℤ) - 1 + 3 * ∑ i, h i
          z = -2 ∨ z = 0 ∨ z = 2) :
    let wt := ((p/2 : ℕ) : ℤ) + 1 + excess mark h
    let ch := ((p/2 : ℕ) : ℤ) - 1 + 3 * ∑ i, h i
    positives h = 0 ∧ (wt = 8 ∨ wt = 10) ∧
      ((p = 11 ∧ ch = -2) ∨ (p = 13 ∧ ch = 2)) := by
  obtain ⟨hk,hr,hn,ha,hb⟩ := support_bounds mark h
  dsimp only at hz ⊢
  rw [cost_sum] at hc ⊢
  rw [charge_sum mark h] at hz ⊢
  have hh := triple_cases hp hl hk hr hn ha hb (by omega) hz
  omega

theorem sign_counts (t : ℕ) (ht : 6 ≤ t) :
    2 * (Nat.choose 5 2 + 6) = 32 ∧ 2*(5+5*(t-5)+(t-6)) ≤ 12*t := by
  norm_num [Nat.choose]
  omega

end A60.Short
