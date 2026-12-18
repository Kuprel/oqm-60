import A60.PathWalk
import A60.Moments

open A60.PathWalk

/-! Converting the reduced frequency list into all path moments. -/
noncomputable section
namespace A60.FourPrime
variable {p : ℕ}

lemma size_cast (h : 7 ≤ p) :
    ((4*p-1:ℕ):ℝ) = 4*(p:ℝ)-1 := by
  rw [Nat.cast_sub (by omega)]
  push_cast
  rfl

lemma spectrum_cases (h : 7 ≤ p) (r : Fin (4*p-1)) :
    (r.val+1 = 2*p ∧ eigenvalue r = 0) ∨
    ∃ i : Mode p, (r.val = i.val ∧ eigenvalue r = freq p i) ∨
      (r.val+i.val+2 = 4*p ∧ eigenvalue r = -freq p i) := by
  have hp : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  rw [eigenvalue, size_cast h, sub_add_cancel]
  rcases lt_trichotomy (r.val+1) (2*p) with hl|he|hg
  · exact .inr ⟨⟨r.val, by omega⟩,.inl ⟨rfl,rfl⟩⟩
  · left
    have he' : (r.val:ℝ)+1 = 2*p := by exact_mod_cast he
    refine ⟨he, ?_⟩
    rw [he',show 2*(p:ℝ)*Real.pi/(4*p) = Real.pi/2 by field_simp; norm_num,Real.cos_pi_div_two,mul_zero]
  · let i : Mode p := ⟨4*p-r.val-2, by omega⟩
    have hi : r.val+i.val+2 = 4*p := by simp only [i]; omega
    have hi' : (r.val:ℝ) + i.val + 2 = 4*p := by exact_mod_cast hi
    refine .inr ⟨i,.inr ⟨hi,?_⟩⟩
    have hr : ((r.val:ℝ)+1)*Real.pi/(4*p) =
        Real.pi - ((i.val:ℝ)+1)*Real.pi/(4*p) := by
      field_simp
      linear_combination hi'
    rw [hr, Real.cos_pi_sub, freq, mul_neg]

private def meanCos {k : ℕ} (t w : Fin k → ℝ) (x : ℝ) :=
  ∑ j, w j * Real.cos (x * t j)

private lemma negFreq {k : ℕ} (t w : Fin k → ℝ) (x : ℝ) :
    meanCos t w (-x) = meanCos t w x := by simp [meanCos]

private lemma reverseFreq {k : ℕ} (t w : Fin k → ℝ) (x y : ℝ) :
    meanCos t w (y-x) = meanCos t w (x-y) := by rw [← neg_sub x y, negFreq]

set_option maxHeartbeats 600000 in
theorem expand_moments (h : 7 ≤ p) {k : ℕ} (t w : Fin k → ℝ)
    (hw : (∑ j, w j) = 1)
    (hm : ∀ r : Coord p, (∑ j, w j * Real.cos (gap r * t j)) = desired r)
    (r s : Fin (4*p-1)) :
    (∑ j, w j * Real.cos ((eigenvalue r - eigenvalue s) * t j)) = targetMoment r s := by
  let d : ℝ := -(1/(4*(p:ℝ)-1))
  have plusCase (i j : Mode p) :
      meanCos t w (freq p i + freq p j) = if i.val%2 = j.val%2 then d else 0 := by
    by_cases hij : i < j
    · rw [add_comm]
      simp only [eq_comm (a := i.val%2) (b := j.val%2)]
      simpa only [meanCos, gap, desired, d, if_neg (not_lt.mpr hij.le)] using hm (.inl (j,i))
    · simpa only [meanCos,gap,desired,d,if_neg hij] using hm (.inl (i,j))
  have minusCase (i j : Mode p) (hne : i ≠ j) :
      meanCos t w (freq p i - freq p j) = if i.val%2 = j.val%2 then d else 0 := by
    rcases lt_or_gt_of_ne hne with hij|hji
    · simpa only [meanCos,gap,desired,d,if_pos hij] using hm (.inl (i,j))
    · rw [reverseFreq]
      simp only [eq_comm (a := i.val%2) (b := j.val%2)]
      simpa only [meanCos,gap,desired,d,if_pos hji] using hm (.inl (j,i))
  have singleCase (i : Mode p) :
      meanCos t w (freq p i) = if i.val%2 = 0 then 0 else d := hm (.inr i)
  by_cases hrs : r = s
  · subst s
    simp [targetMoment,hw]
  have hne : r.val ≠ s.val := fun e => hrs (Fin.ext e)
  rw [targetMoment,if_neg hrs,size_cast h]
  change meanCos t w _ = if r.val%2 = s.val%2 then d else 0
  rcases spectrum_cases h r with ⟨hr,er⟩|⟨i,⟨hr,er⟩|⟨hr,er⟩⟩ <;>
    rcases spectrum_cases h s with ⟨hs,es⟩|⟨j,⟨hs,es⟩|⟨hs,es⟩⟩ <;> rw [er,es]
  · omega
  · rw [zero_sub,negFreq,singleCase]; split_ifs <;> first | rfl | omega
  · rw [zero_sub,neg_neg,singleCase]; split_ifs <;> first | rfl | omega
  · rw [sub_zero,singleCase]; split_ifs <;> first | rfl | omega
  · rw [minusCase _ _ (by intro e; subst j; omega)]; split_ifs <;> first | rfl | omega
  · rw [sub_neg_eq_add,plusCase]; split_ifs <;> first | rfl | omega
  · rw [sub_zero,negFreq,singleCase]; split_ifs <;> first | rfl | omega
  · rw [show -freq p i - freq p j = -(freq p i + freq p j) by ring,negFreq,plusCase]
    split_ifs <;> first | rfl | omega
  · rw [neg_sub_neg,reverseFreq,minusCase _ _ (by intro e; subst j; omega)]
    split_ifs <;> first | rfl | omega

end A60.FourPrime
