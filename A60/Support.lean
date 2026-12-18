import A60.Goals
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

open A60.PathWalk

/-! Carathéodory compression of any finite uniform law. -/
noncomputable section
namespace A60
open Finset

abbrev GapIndex (N : ℕ) := Test (N/2) (N%2)

def gapLeft {N : ℕ} (i : GapIndex N) : Fin N :=
  ⟨N/2-1-i.1.val, by omega⟩

def gapRight {N : ℕ} (i : GapIndex N) : Fin N :=
  ⟨(gapLeft (N := N) i).val+1+i.2.val, by
    have h := i.2.isLt
    simp only [gapLeft]
    omega⟩

def gapVector (N : ℕ) (t : ℝ) : GapIndex N → ℝ :=
  fun i => Real.cos ((eigenvalue (gapLeft (N := N) i) -
    eigenvalue (gapRight (N := N) i))*t)

variable {N : ℕ}

theorem gap_index (r s : Fin N) (hrs : r.val < s.val) (h : r.val+s.val < N) :
    ∃ i : GapIndex N, ∀ t, gapVector N t i =
       Real.cos ((eigenvalue r - eigenvalue s)*t) := by
  let j : Fin (N/2) := ⟨N/2-1-r.val, by omega⟩
  let i : GapIndex N := ⟨j, ⟨s.val-1-r.val, by dsimp [j]; omega⟩⟩
  have hl : gapLeft (N := N) i = r := by
    ext
    dsimp [i,j,gapLeft]
    omega
  have hr : gapRight (N := N) i = s := by
    ext
    dsimp [i,j,gapLeft,gapRight]
    omega
  exact ⟨i, fun t => by rw [gapVector,hl,hr]⟩

theorem gap_coverage (r s : Fin N) (hrs : r ≠ s) :
    ∃ i : GapIndex N, ∀ t, gapVector N t i =
       Real.cos ((eigenvalue r - eigenvalue s)*t) := by
  have cov (u v : Fin N) (huv : u.val < v.val) :
      ∃ i : GapIndex N, ∀ t, gapVector N t i =
        Real.cos ((eigenvalue u - eigenvalue v)*t) := by
    by_cases h : u.val+v.val < N
    · exact gap_index u v huv h
    have hu := Fin.val_rev u
    have hv := Fin.val_rev v
    obtain ⟨i,hi⟩ := gap_index v.rev u.rev (by omega) (by omega)
    exact ⟨i,fun t => by rw [hi,eigenvalue_rev,eigenvalue_rev,neg_sub_neg]⟩
  by_cases h : r.val < s.val
  · exact cov r s h
  obtain ⟨i,hi⟩ := cov s r (by omega)
  exact ⟨i, fun t => by rw [hi, ← neg_sub, neg_mul, Real.cos_neg]⟩

theorem mix_weighted {k : ℕ} (t w : Fin k → ℝ) (u v : Fin N) :
    (∑ i, w i * mixingMatrix N (t i) u v) =
    ∑ r : Fin N, ∑ s : Fin N,
      (∑ i, w i * Real.cos ((eigenvalue r - eigenvalue s)*t i)) *
        (projector r u v * projector s u v) := by
  simp only [mixing_expansion, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem same_law {k l : ℕ} (t w : Fin k → ℝ) (t' w' : Fin l → ℝ)
    (hw : ∑ i, w i = 1) (hw' : ∑ i, w' i = 1)
    (he : (∑ i, w' i • gapVector N (t' i)) = ∑ i, w i • gapVector N (t i)) (u v : Fin N) :
    (∑ i, w' i * mixingMatrix N (t' i) u v) = ∑ i, w i * mixingMatrix N (t i) u v := by
  rw [mix_weighted,mix_weighted]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  by_cases hrs : r = s
  · subst s
    simp [hw,hw']
  obtain ⟨i,hi⟩ := gap_coverage r s hrs
  have h := congrFun he i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul, hi] at h
  rw [h]

end A60
end

noncomputable section
namespace A60
open Finset

/-- A finite uniform law with distinct positive times and the support bound. -/
def SmallLaw (N : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k ≤ N^2/4+1 ∧ ∃ t w : Fin k → ℝ,
    Function.Injective t ∧ (∀ i, 0 < t i) ∧ (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
    ∀ u v : Fin N, (∑ i, w i * mixingMatrix N (t i) u v) = 1 / (N : ℝ)

theorem UniformLaw.compress {N : ℕ} (h : UniformLaw N) : SmallLaw N := by
  classical
  obtain ⟨k,_,t,w,ht,hw,hs,hm⟩ := h
  let v : Fin k → GapIndex N → ℝ := fun i => gapVector N (t i)
  have hx : (∑ i, w i • v i) ∈ convexHull ℝ (Set.range v) :=
    (convex_convexHull ℝ _).sum_mem (fun i _ => (hw i).le) hs
      (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))
  obtain ⟨ι,hι,z,b,hz,ha,hb,hs',he⟩ := eq_pos_convex_span_of_mem_convexHull hx
  let _ : Fintype ι := hι
  have hsize : Fintype.card ι ≤ N^2/4+1 := by
    calc
      _ ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range z)) + 1 :=
        ha.card_le_finrank_succ
      _ ≤ Module.finrank ℝ (GapIndex N → ℝ) + 1 :=
        Nat.add_le_add_right (Submodule.finrank_le _) _
      _ = _ := by rw [Module.finrank_pi,full_count]
  have hn : 0 < Fintype.card ι := by
    by_contra! hc
    have := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hc)
    simp at hs'
  have ht' (i : ι) : ∃ j : Fin k, gapVector N (t j) = z i := hz (Set.mem_range_self i)
  choose j hj using ht'
  let e := (Fintype.equivFin ι).symm
  let t' (i) := t (j (e i))
  let w' (i) := b (e i)
  have hu : ∑ i, w' i = 1 := (e.sum_comp b).trans hs'
  refine ⟨_,hn,hsize,t',w',?_,fun i => ht _,fun i => hb _,hu,?_⟩
  · intro i j' hij
    apply e.injective
    apply ha.injective
    rw [← hj, ← hj]
    exact congrArg (gapVector N) hij
  · have hv : (∑ i, w' i • gapVector N (t' i)) = ∑ i, w i • gapVector N (t i) := by
      simp only [w',t',hj]
      exact (e.sum_comp (fun i => b i • z i)).trans he
    intro u y
    rw [same_law t w t' w' hs hu hv,hm]

theorem smallLaw_of_arithmetic (arith : ArithmeticGoal) {N : ℕ}
    (h : Admissible (N+1)) : SmallLaw N :=
  (uniform_of_arithmetic arith h).compress

end A60
end

/-! The obstructions give the required implication from absence of
    parity collisions to the allowed arithmetic classes. -/
noncomputable section
namespace A60

/-- Equal positive gaps must come from spacings of the same parity. -/
def NoCollision (N : ℕ) : Prop :=
  ∀ r s a b : Fin N, r < s → a < b →
    eigenvalue r - eigenvalue s = eigenvalue a - eigenvalue b →
    (s.val-r.val)%2 = (b.val-a.val)%2

namespace Obstruction
open Real

def theta (q i : ℕ) := 2 * cos ((i:ℝ) * π / q)

theorem labels {N q : ℕ} (hn : N+1 = q) (h : NoCollision N)
    (r s a b : ℕ) (hr : 0 < r) (hrs : r < s) (hs : s < q)
    (ha : 0 < a) (hab : a < b) (hb : b < q)
    (he : theta q r - theta q s = theta q a - theta q b) :
    (s-r)%2 = (b-a)%2 := by
  let f (i : ℕ) (hi : i < q) : Fin N := ⟨i-1,by omega⟩
  have hf (i) (hi : i < q) (hp : 0 < i) : eigenvalue (f i hi) = theta q i := by
    simp only [f,eigenvalue,theta,← hn, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub (show 1 ≤ i by omega), sub_add_cancel]
  have hv := h (f r (by omega)) (f s hs) (f a (by omega)) (f b hb)
    (by simp only [Fin.lt_def,f]; omega) (by simp only [Fin.lt_def,f]; omega)
    (by rw [hf r (by omega) hr, hf s hs (by omega), hf a (by omega) ha, hf b hb (by omega)]; exact he)
  simp only [f] at hv
  omega

theorem sixth (x : ℝ) :
    2*cos x - 2*cos (π/3-x) = 2*cos (π/3+x) - 2*cos (π/2) := by
  rw [cos_add,cos_sub,cos_pi_div_three,cos_pi_div_two]
  ring

theorem six {N k : ℕ} (hn : N+1 = 6*k) (hk : 2 ≤ k) (h : NoCollision N) : False := by
  let a := if k%2 = 0 then 1 else 2
  have ha : 0 < a ∧ a < k ∧ (k-a)%2 = 1 := by unfold a; split <;> omega
  have he : theta (6*k) a - theta (6*k) (2*k-a) =
      theta (6*k) (2*k+a) - theta (6*k) (3*k) := by
    unfold theta
    have hnz : (k:ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    push_cast [Nat.cast_sub (show a ≤ 2*k by omega)]
    convert sixth ((a:ℝ)*π/(6*k)) using 4 <;> field_simp <;> ring
  have he' := labels hn h a (2*k-a) (2*k+a) (3*k) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) he
  omega

theorem telescope (x t : ℝ) : 2*cos x * cos t = cos (x-t) + cos (x+t) := by
  rw [cos_sub,cos_add]
  ring

theorem five : 2*cos (π/5) - 2*cos (2*π/5) = 1 := by
  apply mul_right_cancel₀ (cos_pos_of_mem_Ioo
    (x := π/10) ⟨by linarith [pi_pos],by linarith [pi_pos]⟩).ne'
  rw [sub_mul,telescope,telescope, show π/5-π/10 = π/10 by ring,
    show 2*π/5-π/10 = π/5+π/10 by ring,show 2*π/5+π/10 = π/2 by ring,cos_pi_div_two]
  ring

theorem seven : 2*cos (π/7) - 2*cos (2*π/7) + 2*cos (3*π/7) = 1 := by
  apply mul_right_cancel₀ (cos_pos_of_mem_Ioo
    (x := π/14) ⟨by linarith [pi_pos],by linarith [pi_pos]⟩).ne'
  rw [add_mul,sub_mul,telescope,telescope,telescope,show π/7-π/14 = π/14 by ring,
    show 2*π/7-π/14 = π/7+π/14 by ring,show 3*π/7-π/14 = 2*π/7+π/14 by ring,
    show 3*π/7+π/14 = π/2 by ring,cos_pi_div_two]
  ring

end Obstruction
end A60
end

noncomputable section
namespace A60
namespace Obstruction
open Real

theorem scale (q i k : ℕ) (hk : 0 < k) : theta (q*k) (i*k) = theta q i := by
  have hnz : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold theta
  push_cast
  rw [show (i:ℝ)*k*π = i*π*k by ring, mul_div_mul_right _ _ hnz]

theorem fifteen : theta 15 1 - theta 15 3 = theta 15 4 - theta 15 5 := by
  have hs := sixth (π/15)
  rw [show π/3-π/15 = 4*π/15 by ring, show π/3+π/15 = 2*π/5 by ring,
    cos_pi_div_two] at hs
  unfold theta
  push_cast
  rw [one_mul, show 3*π/15 = π/5 by ring, show 5*π/15 = π/3 by ring, cos_pi_div_three]
  linarith [five]

theorem twenty_one : theta 21 3 - theta 21 6 = theta 21 7 - theta 21 9 := by
  unfold theta
  push_cast
  rw [show 3*π/21 = π/7 by ring, show 6*π/21 = 2*π/7 by ring,
    show 7*π/21 = π/3 by ring, show 9*π/21 = 3*π/7 by ring, cos_pi_div_three]
  linarith [seven]

end Obstruction
open Obstruction

theorem NoCollision.admissible {N : ℕ} (h : NoCollision N) (hn : 2 ≤ N) :
    Admissible (N+1) := by
  have h₆ : ¬(6 ∣ N+1 ∧ 12 ≤ N+1) := by
    rintro ⟨⟨k,hk⟩,hbig⟩
    exact six hk (by omega) h
  refine ⟨by omega,h₆,?_,?_⟩
  · rintro ⟨k,hk⟩
    have hp : 0 < k := by omega
    have he : theta (15*k) (1*k) - theta (15*k) (3*k) =
        theta (15*k) (4*k) - theta (15*k) (5*k) := by
      simp only [scale _ _ _ hp]
      exact fifteen
    have hpar := labels hk h (1*k) (3*k) (4*k) (5*k) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) he
    omega
  · rintro ⟨k,hk⟩
    have hp : 0 < k := by omega
    have he : theta (21*k) (3*k) - theta (21*k) (6*k) =
        theta (21*k) (7*k) - theta (21*k) (9*k) := by
      simp only [scale _ _ _ hp]
      exact twenty_one
    have hpar := labels hk h (3*k) (6*k) (7*k) (9*k) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) he
    omega

theorem noCollision_suffices (arith : ArithmeticGoal) {N : ℕ}
    (hn : 2 ≤ N) (h : NoCollision N) : SmallLaw N :=
  smallLaw_of_arithmetic arith (h.admissible hn)

end A60
end
