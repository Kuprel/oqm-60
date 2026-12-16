import A60.Words

/-! Signed walks counted by the multiset of absolute, nonzero coordinates. -/
noncomputable section
namespace A60.Words
open Finset
variable {ι : Type} [Fintype ι]

abbrev Shape := Multiset ℕ
def atom (d : ℕ) : Shape := if d = 0 then 0 else {d}
def shape (v : V ι) : Shape := ∑ i, atom (v i).natAbs

@[simp] theorem atom_zero : atom 0 = 0 := if_pos rfl
@[simp] theorem atom_succ (d : ℕ) : atom (d+1) = {d+1} := if_neg (by omega)
@[simp] theorem shape_zero : shape (0 : V ι) = 0 := by simp [shape]

theorem sum_atoms {A : Type} [AddCommMonoid A] (f : ℕ → A) (v : V ι) :
    ((shape v).map f).sum = ∑ i, if v i = 0 then 0 else f (v i).natAbs := by
  let L : Shape →+ A :=
    { toFun := fun m => (m.map f).sum
      map_zero' := by simp
      map_add' := by intro x y; simp }
  change L (∑ i, atom (v i).natAbs) = _
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  change ((atom (v i).natAbs).map f).sum = _
  by_cases h : v i = 0 <;> simp [h,atom]

theorem shape_sum (v : V ι) : (shape v).sum = weight v := by
  have h := sum_atoms id v
  rw [Multiset.map_id] at h
  rw [h,weight]
  exact sum_congr rfl fun i _ => by split <;> simp_all

theorem weight_eq_zero {v : V ι} : weight v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (v j).natAbs)).mp
      h i (mem_univ i)
    exact Int.natAbs_eq_zero.mp hi
  · rintro rfl
    exact weight_zero

@[simp] theorem shape_eq_zero {v : V ι} : shape v = 0 ↔ v = 0 := by
  constructor
  · intro h
    apply weight_eq_zero.mp
    rw [← shape_sum,h,Multiset.sum_zero]
  · rintro rfl
    exact shape_zero

variable [DecidableEq ι]

theorem shape_at (v : V ι) (i : ι) :
    shape v = atom (v i).natAbs + ∑ j ∈ univ.erase i, atom (v j).natAbs := by
  exact (add_sum_erase _ (fun j => atom (v j).natAbs) (mem_univ i)).symm

theorem erase_at (v : V ι) (i : ι) :
    (shape v).erase (v i).natAbs = ∑ j ∈ univ.erase i, atom (v j).natAbs := by
  rw [shape_at v i]
  cases (v i).natAbs with
  | zero =>
    rw [atom_zero,zero_add,Multiset.erase_of_notMem]
    rw [Multiset.mem_sum]
    rintro ⟨j,_,hj⟩
    unfold atom at hj
    split at hj <;> simp_all
    omega
  | succ d => rw [atom_succ,Multiset.singleton_add,Multiset.erase_cons_head]

theorem shape_replace (v u : V ι) (i : ι) (h : ∀ j, j ≠ i → u j = v j) :
    shape u = atom (u i).natAbs + (shape v).erase (v i).natAbs := by
  rw [shape_at u i, erase_at]
  exact congrArg (_ + ·) (sum_congr rfl fun j hj => by rw [h j (mem_erase.mp hj).1])

theorem unit_profile (i : ι) : shape (unit i) = {1} := by
  rw [shape_replace 0 (unit i) i (by intro j hj; simp [unit,hj])]
  simp [unit]

end A60.Words
end

noncomputable section
namespace A60.Words
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The correction to the two steps into an unused coordinate. -/
def changeAt (H : Shape → ℚ) (L : Shape) (d : ℕ) : ℚ :=
  H ((d+1) ::ₘ (L.erase d)) + H (atom (d-1) + L.erase d) - 2*H (1 ::ₘ L)

def advance (n s : ℚ) (H : Shape → ℚ) (L : Shape) :=
  s*H L + (2*n*H (1 ::ₘ L) + (L.map (changeAt H L)).sum)

theorem one_step (H : Shape → ℚ) (v : V ι) (i : ι) :
    H (shape (v+unit i)) + H (shape (v-unit i)) =
      2*H (1 ::ₘ shape v) + if v i = 0 then 0 else changeAt H (shape v) (v i).natAbs := by
  have hp := shape_replace v (v+unit i) i (by intro j hj; simp [unit,hj])
  have hm := shape_replace v (v-unit i) i (by intro j hj; simp [unit,hj])
  simp only [Pi.add_apply,Pi.sub_apply,unit,if_pos] at hp hm
  rw [hp,hm]
  split_ifs with hi
  · rw [hi,show ((0:ℤ)+1).natAbs = 1 by decide, show ((0:ℤ)-1).natAbs = 1 by decide,
      Multiset.erase_of_notMem]
    · rw [atom_succ 0,Multiset.singleton_add]
      ring
    · rw [Int.natAbs_zero,shape,Multiset.mem_sum]
      rintro ⟨j,_,hj⟩
      unfold atom at hj
      split at hj <;> simp_all
      omega
  · unfold changeAt
    rcases lt_or_gt_of_ne hi with h|h
    · rw [show (v i+1).natAbs = (v i).natAbs-1 by omega,
        show (v i-1).natAbs = (v i).natAbs+1 by omega, atom_succ,Multiset.singleton_add]
      ring
    · rw [show (v i+1).natAbs = (v i).natAbs+1 by omega,
        show (v i-1).natAbs = (v i).natAbs-1 by omega, atom_succ,Multiset.singleton_add]
      ring

theorem step_shape (s : ℚ) (H : Shape → ℚ) (v : V ι) :
    step s (fun u => H (shape u)) v = advance (Fintype.card ι) s H (shape v) := by
  rw [step_apply, advance, sum_atoms]
  simp only [one_step,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  ring

def walks (n s : ℚ) : ℕ → Shape → ℚ
  | 0, L => if L = 0 then 1 else 0
  | k+1, L => if k+1 < L.sum then 0 else advance n s (walks n s k) L

theorem step_vanish (s : ℚ) (k : ℕ) (v : V ι) (hv : k < weight v) :
    ((step s)^k : Op ι) delta v = 0 := by
  have ht := (step_local (ι := ι) s).pow k
  have he : ((step s)^k : Op ι) delta v = ((step s)^k : Op ι) 0 v := by
    apply ht
    intro z hz _
    have hne : v + z ≠ 0 := by
      intro h
      rw [eq_neg_of_add_eq_zero_left h,weight_neg] at hv
      omega
    exact if_neg hne
  rw [he,map_zero]
  rfl

theorem step_walks (s : ℚ) (k : ℕ) (v : V ι) :
    ((step s)^k : Op ι) delta v = walks (Fintype.card ι) s k (shape v) := by
  induction k generalizing v with
  | zero => simp [walks,delta]
  | succ k ih =>
    rw [walks,shape_sum]
    split
    · exact step_vanish _ _ _ (by assumption)
    · rw [pow_succ',Module.End.mul_apply,show (step s ^ k : Op ι) delta =
        (fun u => walks (Fintype.card ι) s k (shape u)) from funext ih,step_shape]

end A60.Words
end

noncomputable section
namespace A60.Words

def oddValue (n : ℚ) (L : Shape) : ℚ :=
  walks n 0 8 L / 70 - 18*n*(walks n 0 6 L / 20) + 113*n^2*(walks n 0 4 L / 6) -
    288*n^3*(walks n 0 2 L / 2) + 256*n^4*walks n 0 0 L

def evenValue (n s : ℚ) (L : Shape) : ℚ :=
  walks n s 8 L - 28*(2*n)*walks n s 6 L + 276*(2*n)^2*walks n s 4 L -
    1120*(2*n)^3*walks n s 2 L + 1600*(2*n)^4*walks n s 0 L

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem odd_value (v : V ι) :
    oddOp delta v = if charge v = 0 then oddValue (Fintype.card ι) (shape v) else 0 := by
  unfold oddOp oddValue
  simp only [square_apply]
  have h₁ := paired 1 v
  rw [pow_one] at h₁
  have hz : delta v = walks (Fintype.card ι) 0 0 (shape v) := by simp [walks,delta]
  rw [paired 4,paired 3,paired 2,h₁]
  split_ifs with hc
  · simp only [step_walks,hz]
    norm_num [Nat.choose]
    ring
  · have hv : v ≠ 0 := by rintro rfl; simp at hc
    simp [delta,hv]

theorem even_value (s : ℚ) (v : V ι) :
    evenOp s delta v = evenValue (Fintype.card ι) s (shape v) := by
  simp only [evenOp,evenValue,square_apply,← pow_mul,step_walks]
  have hz : delta v = walks (Fintype.card ι) s 0 (shape v) := by simp [walks,delta]
  rw [hz]
  norm_num
  ring

end A60.Words
end
