import A60.Pentads

/-! A signed double-counting formula for the mass and moment estimates. -/

noncomputable section
namespace A60.Pentads
open Words Words.Table Finset EvenCase Multiplier Bands Triples
variable {m N t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

def twoTests (F : V (Fin m) → ℚ) (i j : Fin m) :=
  F (unit i-unit j) + F (unit i+unit j)

def budget (F : V (Fin m) → ℚ) :=
  ∑ p : Test m 1, 2 * F (testVec p)

theorem split_one (F : V (Fin m) → ℚ) (i : Fin m) :
    (∑ j : Fin (2*i.val+1+1), F (testVec (m := m) (l := 1) ⟨i,j⟩)) =
    (∑ j : Fin m, if j < i then twoTests F i j else 0) + F (unit i+unit i) + F (unit i) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have h₁ : testVec (m := m) (l := 1) ⟨i,Fin.last (2*i.val+1)⟩ = unit i := by
    rw [testVec,dif_neg (by dsimp;omega),dif_neg (by dsimp;omega)]
  have h₂ : testVec (m := m) (l := 1) ⟨i,(Fin.last (2*i.val)).castSucc⟩ = unit i+unit i := by
    rw [testVec,dif_neg (by dsimp;omega),dif_pos (by dsimp;omega)]
    congr 2
    ext
    dsimp
    omega
  rw [h₁,h₂]
  congr 2
  let g (x : ℕ) : ℚ := if h : x < i.val then twoTests F i ⟨x,by omega⟩ else 0
  have hg : (∑ j : Fin m, if j < i then twoTests F i j else 0) = ∑ j : Fin i.val, g j.val := by
    trans ∑ j : Fin m, g j.val
    · apply sum_congr rfl
      intro j _
      by_cases h : j < i
      · rw [if_pos h,show g j.val = _ from dif_pos h]
      · rw [if_neg h,show g j.val = _ from dif_neg h]
    rw [Fin.sum_univ_eq_sum_range,Fin.sum_univ_eq_sum_range]
    symm
    apply sum_subset (range_mono i.isLt.le)
    exact fun x _ hx => dif_neg (by simpa only [mem_range] using hx)
  rw [hg]
  let f (x : Fin (2*i.val)) := F (testVec (m := m) (l := 1) ⟨i,x.castSucc.castSucc⟩)
  have hf : (∑ x, f x) = ∑ x : Fin (i.val+i.val), f (Fin.cast (two_mul i.val).symm x) :=
    (finCongr (two_mul i.val).symm).sum_comp f |>.symm
  rw [hf,Fin.sum_univ_add,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  dsimp only [f,g,twoTests]
  rw [dif_pos j.isLt,testVec,dif_pos (by dsimp;omega),testVec,
    dif_neg (by dsimp;omega),dif_pos (by dsimp;omega)]
  congr 4
  ext
  dsimp
  omega

end A60.Pentads
end

noncomputable section
namespace A60.Pentads
open Words Words.Table Finset EvenCase Multiplier Bands Triples
variable {m N t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

def loops (F : V (Fin m) → ℚ) (i : Fin m) := 2*(F (unit i+unit i)+F (unit i))

def ordered (F : V (Fin m) → ℚ) := off (twoTests F) + ∑ i, loops F i

theorem split_budget (F : V (Fin m) → ℚ) (h : ∀ v, F (-v) = F v) :
    budget F = ordered F := by
  have sym (i j) : twoTests F i j = twoTests F j i := by
    rw [twoTests,twoTests,← h (unit i-unit j),neg_sub,add_comm (unit i) (unit j)]
  have he := lower_total (twoTests F) sym
  rw [← mul_sum,Fintype.sum_sigma] at he
  simp only [lower_row] at he
  rw [budget,← mul_sum,Fintype.sum_sigma,ordered,← he]
  simp only [split_one,sum_add_distrib,loops,← mul_sum]
  ring

theorem budget_add (F G : V (Fin m) → ℚ) :
    budget (F+G) = budget F + budget G := by
  simp [budget,mul_add,sum_add_distrib]

theorem budget_sum {α : Type} (R : Finset α) (F : α → V (Fin m) → ℚ) :
    budget (∑ r ∈ R, F r) = ∑ r ∈ R, budget (F r) := by
  simp only [budget,Finset.sum_apply,mul_sum]
  rw [sum_comm]

def response (s : ℚ) (r v : V (Fin m)) := evenValue m s (shape (v-r))

def paired (s : ℚ) (r v : V (Fin m)) :=
  |response s r v| + |response s r (-v)|

theorem response_flip (s : ℚ) (r v : V (Fin m)) : response s (-r) v = response s r (-v) := by
  rw [response,response,← shape_neg (v - -r),neg_sub,show -r - v = -v-r by abel]

theorem paired_symm (s : ℚ) (r v : V (Fin m)) : paired s r (-v) = paired s r v := by
  rw [paired,paired,neg_neg,add_comm]

theorem even_errors (s : ℚ) (R : Finset (V (Fin m))) (hr : ∀ v, -v ∈ R ↔ v ∈ R) :
    2 * budget (fun v => |∑ r ∈ R, response s r v|) ≤ ∑ r ∈ R, ordered (paired s r) := by
  have h (v : V (Fin m)) :
      (∑ r ∈ R, |response s r v|) = ∑ r ∈ R, |response s r (-v)| := by
    have he : R.image Neg.neg = R := by ext; simp [neg_eq_iff_eq_neg,hr]
    calc
      _ = ∑ r ∈ R.image Neg.neg, |response s r v| := by rw [he]
      _ = _ := by rw [sum_image neg_injective.injOn];simp only [response_flip]
  simp only [← split_budget (paired s _) (paired_symm s _)]
  rw [← budget_sum,budget,budget,mul_sum]
  apply sum_le_sum
  intro i _
  rw [Finset.sum_apply]
  simp only [paired,sum_add_distrib]
  rw [← h]
  linarith [abs_sum_le_sum_abs (fun r => response s r (testVec i)) R]

end A60.Pentads
end

noncomputable section
namespace A60.Pentads
open Words Words.Table Finset EvenCase Multiplier Bands Triples
variable {m N t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

def cross (n s : ℚ) (L : Shape) (x y : ℤ) : ℚ :=
  |evenValue n s (pairShift L x (-y))| + |evenValue n s (pairShift L (-x) y)| +
  (|evenValue n s (pairShift L x y)| + |evenValue n s (pairShift L (-x) (-y))|)

def axial (n s : ℚ) (L : Shape) (x : ℤ) : ℚ :=
  2*(|evenValue n s (dblShift L x)| + |evenValue n s (dblShift L (-x))| +
    (|evenValue n s (oneShift L x)| + |evenValue n s (oneShift L (-x))|))

theorem cross_eq (s : ℚ) (r : V (Fin m)) {i j : Fin m} (h : i ≠ j) :
    twoTests (paired s r) i j = cross m s (shape r) (r i) (r j) := by
  simp only [twoTests,paired,← response_flip]
  simp only [response,shape_sub _ h,shape_add _ h,shape_neg,
    Pi.neg_apply,neg_neg,cross]

theorem axial_eq (s : ℚ) (r : V (Fin m)) (i : Fin m) :
    loops (paired s r) i = axial m s (shape r) (r i) := by
  simp only [loops,paired,← response_flip]
  simp only [response,shape_single,shape_dbl,shape_neg,
    Pi.neg_apply,axial]

theorem indicator_sum (r : V (Fin m)) (x : ℚ) :
    (∑ i, if r i = 0 then 0 else x) = (active r).card*x := by
  rw [active]
  simp only [← ite_not (r _ = 0),← sum_filter,sum_const,nsmul_eq_mul]

theorem ordered_of_constants (s : ℚ) (r : V (Fin m)) (a b : ℚ)
    (hc : ∀ i j, cross m s (shape r) (r i) (r j) =
      if r i = 0 then 0 else if r j = 0 then 0 else a)
    (ha : ∀ i, axial m s (shape r) (r i) = if r i = 0 then 0 else b) :
    ordered (paired s r) =
      (active r).card*((active r).card*a)-((active r).card*a) + (active r).card*b := by
  let F := fun i j => if r i = 0 then 0 else if r j = 0 then 0 else a
  have he : off (twoTests (paired s r)) = off F :=
    off_congr fun i j h => (cross_eq _ _ h).trans (hc i j)
  have hrow (i) : (∑ j, F i j) = if r i = 0 then 0 else (active r).card*a := by
    by_cases h : r i = 0
    · simp [F,h]
    · simp only [F,if_neg h];exact indicator_sum r a
  have hd (i) : F i i = if r i = 0 then 0 else a := by unfold F;split <;> simp [*]
  rw [ordered,he,off_eq]
  simp only [axial_eq,ha,hrow,hd,indicator_sum]

def ten : Shape := M [1,1,1,1,1,1,1,1,1,1]
def five2 : Shape := M [2,2,2,2,2]

theorem full_11222 (n s : ℚ) : evenValue n s (M [1,1,2,2,2]) = 5040 := by
  rw [evenValue,w8_11222,cutoff n s 6 (M [1,1,2,2,2]) (by decide +kernel),
    cutoff n s 4 (M [1,1,2,2,2]) (by decide +kernel),
    cutoff n s 2 (M [1,1,2,2,2]) (by decide +kernel),
    cutoff n s 0 (M [1,1,2,2,2]) (by decide +kernel)]
  ring

theorem full_2222 (n s : ℚ) : evenValue n s (M [2,2,2,2]) = 2520 := by
  rw [evenValue,w8_2222,cutoff n s 6 (M [2,2,2,2]) (by decide +kernel),
    cutoff n s 4 (M [2,2,2,2]) (by decide +kernel),
    cutoff n s 2 (M [2,2,2,2]) (by decide +kernel),
    cutoff n s 0 (M [2,2,2,2]) (by decide +kernel)]
  ring

end A60.Pentads
end

noncomputable section
namespace A60.Pentads
open Words Words.Table Finset EvenCase Multiplier Bands Triples
variable {m N t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

theorem ten_s0 (n s : ℚ) : evenValue n s (pairShift ten (0) (0)) = 0 := by
  exact beyond _ _ _ (by decide +kernel)

theorem ten_s1 (n s : ℚ) : evenValue n s (pairShift ten (0) (1)) = 0 := by
  exact beyond _ _ _ (by decide +kernel)

theorem ten_s2 (n s : ℚ) : evenValue n s (pairShift ten (0) (-1)) = 0 := by
  exact beyond _ _ _ (by decide +kernel)

theorem ten_s3 (n s : ℚ) : evenValue n s (pairShift ten (1) (0)) = 0 := by
  exact beyond _ _ _ (by decide +kernel)

theorem ten_s4 (n s : ℚ) : evenValue n s (pairShift ten (1) (1)) = 40320 := by
  rw [show pairShift ten (1) (1) = M [1,1,1,1,1,1,1,1] by decide +kernel, full_11111111]

theorem ten_s5 (n s : ℚ) : evenValue n s (pairShift ten (1) (-1)) = 0 := by
  exact beyond _ _ _ (by decide +kernel)

theorem ten_s6 (n s : ℚ) : evenValue n s (pairShift ten (-1) (0)) = 0 := by
  exact beyond _ _ _ (by decide +kernel)

theorem ten_s7 (n s : ℚ) : evenValue n s (pairShift ten (-1) (1)) = 0 := by
  exact beyond _ _ _ (by decide +kernel)

theorem ten_s8 (n s : ℚ) : evenValue n s (pairShift ten (-1) (-1)) = 0 := by
  exact beyond _ _ _ (by decide +kernel)

theorem ten_s9 (n s : ℚ) : evenValue n s (oneShift ten (0)) = 0 := by
  exact beyond _ _ _ (by decide +kernel)

theorem ten_s10 (n s : ℚ) : evenValue n s (oneShift ten (1)) = 0 := by
  exact beyond _ _ _ (by decide +kernel)

theorem ten_s11 (n s : ℚ) : evenValue n s (oneShift ten (-1)) = 0 := by
  exact beyond _ _ _ (by decide +kernel)

theorem ten_s12 (n s : ℚ) : evenValue n s (dblShift ten (0)) = 0 := by
  exact beyond _ _ _ (by decide +kernel)

theorem ten_s13 (n s : ℚ) : evenValue n s (dblShift ten (1)) = 0 := by
  exact beyond _ _ _ (by decide +kernel)

theorem ten_s14 (n s : ℚ) : evenValue n s (dblShift ten (-1)) = 0 := by
  exact beyond _ _ _ (by decide +kernel)

theorem ten_cross (n s : ℚ) {x y : ℤ} (hx : x = 0 ∨ x = 1 ∨ x = -1)
    (hy : y = 0 ∨ y = 1 ∨ y = -1) :
    cross n s ten x y = if x = 0 then 0 else if y = 0 then 0 else 40320 := by
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    norm_num [cross,ten_s0,ten_s1,ten_s2,ten_s3,ten_s4,ten_s5,ten_s6,ten_s7,ten_s8]

theorem ten_axial (n s : ℚ) {x : ℤ} (hx : x = 0 ∨ x = 1 ∨ x = -1) :
    axial n s ten x = if x = 0 then 0 else 0 := by
  rcases hx with rfl|rfl|rfl <;> norm_num [axial,ten_s9,ten_s10,ten_s11,ten_s12,ten_s13,ten_s14]

theorem five2_s0 (n s : ℚ) : evenValue n s (pairShift five2 (0) (0)) = 0 := by
  exact beyond _ _ _ (by decide +kernel)

theorem five2_s1 (n s : ℚ) : evenValue n s (pairShift five2 (0) (2)) = 0 := by
  exact beyond _ _ _ (by decide +kernel)

theorem five2_s2 (n s : ℚ) : evenValue n s (pairShift five2 (0) (-2)) = 0 := by
  exact beyond _ _ _ (by decide +kernel)

theorem five2_s3 (n s : ℚ) : evenValue n s (pairShift five2 (2) (0)) = 0 := by
  exact beyond _ _ _ (by decide +kernel)

theorem five2_s4 (n s : ℚ) : evenValue n s (pairShift five2 (2) (2)) = 5040 := by
  rw [show pairShift five2 (2) (2) = M [1,1,2,2,2] by decide +kernel, full_11222]

theorem five2_s5 (n s : ℚ) : evenValue n s (pairShift five2 (2) (-2)) = 0 := by
  exact beyond _ _ _ (by decide +kernel)

theorem five2_s6 (n s : ℚ) : evenValue n s (pairShift five2 (-2) (0)) = 0 := by
  exact beyond _ _ _ (by decide +kernel)

theorem five2_s7 (n s : ℚ) : evenValue n s (pairShift five2 (-2) (2)) = 0 := by
  exact beyond _ _ _ (by decide +kernel)

theorem five2_s8 (n s : ℚ) : evenValue n s (pairShift five2 (-2) (-2)) = 0 := by
  exact beyond _ _ _ (by decide +kernel)

theorem five2_s9 (n s : ℚ) : evenValue n s (oneShift five2 (0)) = 0 := by
  exact beyond _ _ _ (by decide +kernel)

theorem five2_s10 (n s : ℚ) : evenValue n s (oneShift five2 (2)) = 0 := by
  exact beyond _ _ _ (by decide +kernel)

theorem five2_s11 (n s : ℚ) : evenValue n s (oneShift five2 (-2)) = 0 := by
  exact beyond _ _ _ (by decide +kernel)

theorem five2_s12 (n s : ℚ) : evenValue n s (dblShift five2 (0)) = 0 := by
  exact beyond _ _ _ (by decide +kernel)

theorem five2_s13 (n s : ℚ) : evenValue n s (dblShift five2 (2)) = 2520 := by
  rw [show dblShift five2 (2) = M [2,2,2,2] by decide +kernel, full_2222]

theorem five2_s14 (n s : ℚ) : evenValue n s (dblShift five2 (-2)) = 0 := by
  exact beyond _ _ _ (by decide +kernel)

theorem five2_cross (n s : ℚ) {x y : ℤ} (hx : x = 0 ∨ x = 2 ∨ x = -2)
    (hy : y = 0 ∨ y = 2 ∨ y = -2) :
    cross n s five2 x y = if x = 0 then 0 else if y = 0 then 0 else 5040 := by
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    norm_num [cross,five2_s0,five2_s1,five2_s2,five2_s3,five2_s4,five2_s5,five2_s6,five2_s7,five2_s8]

theorem five2_axial (n s : ℚ) {x : ℤ} (hx : x = 0 ∨ x = 2 ∨ x = -2) :
    axial n s five2 x = if x = 0 then 0 else 5040 := by
  rcases hx with rfl|rfl|rfl <;> norm_num [axial,five2_s9,five2_s10,five2_s11,five2_s12,five2_s13,five2_s14]

end A60.Pentads
end

noncomputable section
namespace A60.Pentads
open Words Words.Table Finset EvenCase Multiplier Bands Triples
variable {m N t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

theorem ordered_ten (s : ℚ) (r : V (Fin m)) (hr : r ∈ ones w) :
    ordered (paired s r) = 3628800 := by
  obtain ⟨hv,hu⟩ := mem_filter.mp hr
  have hw := (mem_filter.mp hv).2
  have he : shape r = ten := by rw [unit_shape hu,hw];decide +kernel
  have ha (i) : r i = 0 ∨ r i = 1 ∨ r i = -1 := by have := hu i;omega
  have hc : (active r).card = 10 := by
    have h1 (i) (hi : i ∈ active r) : (r i).natAbs = 1 := by
      have := mem_active.mp hi
      have := hu i
      omega
    have hs := active_weight r
    rw [sum_congr rfl h1,hw] at hs
    simpa using hs
  rw [ordered_of_constants s r 40320 0
    (fun i j => by rw [he];exact ten_cross _ _ (ha i) (ha j))
    (fun i => by rw [he];exact ten_axial _ _ (ha i)),hc]
  norm_num

theorem ordered_twos (e : Family w t) (s : ℚ) (r : V (Fin m)) (hr : r ∈ twos w) :
    ordered (paired s r) = 126000 := by
  obtain ⟨he,hu⟩ := e.twos_shape hr
  have hw := (mem_filter.mp (mem_filter.mp hr).1).2
  have hc : (active r).card = 5 := by
    have h1 (i) (hi : i ∈ active r) : (r i).natAbs = 2 := by
      have := mem_active.mp hi
      have := hu i
      omega
    have hs := active_weight r
    rw [sum_congr rfl h1,hw,sum_const,smul_eq_mul] at hs
    omega
  rw [ordered_of_constants s r 5040 5040
    (fun i j => by rw [he];exact five2_cross _ _ (hu i) (hu j))
    (fun i => by rw [he];exact five2_axial _ _ (hu i)),hc]
  norm_num

def heavy_cost (t : ℚ) := 3628800*t*(t-1)+126000*t

theorem Family.heavy_bound (e : Family w t) (s : ℚ) :
    budget (fun v => |∑ r ∈ heavy w, response s r v|) ≤ heavy_cost t := by
  have hu : ∀ v, -v ∈ heavy w ↔ v ∈ heavy w := by simp [heavy]
  have he := even_errors s _ hu
  have hsum : (∑ r ∈ heavy w, ordered (paired s r)) =
      ((ones w).card:ℚ)*3628800 + (twos w).card*126000 := by
    rw [← sum_filter_add_sum_filter_not (heavy w) (fun r => ∀ i, (r i).natAbs ≤ 1)]
    change (∑ r ∈ ones w, ordered (paired s r)) + (∑ r ∈ twos w, ordered (paired s r)) = _
    rw [sum_congr rfl (g := fun _ => (3628800:ℚ))
        (fun r hr => ordered_ten (w := w) s r hr),
      sum_congr rfl (g := fun _ => (126000:ℚ))
        (fun r hr => ordered_twos e s r hr),sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have ht : ((twos w).card:ℚ) ≤ 2*t := by exact_mod_cast e.twos_count
  have ho : ((ones w).card:ℚ) ≤ 2*t*((t:ℚ)-1) := by
    have ho := e.ones_count
    cases t with
    | zero => norm_num at ho ⊢; simpa using ho
    | succ t =>
      have hh : ((ones w).card:ℚ) ≤ 2*((t:ℚ)+1)*t := by
        rw [Nat.succ_sub_one] at ho
        exact_mod_cast ho
      simpa using hh
  rw [hsum] at he
  unfold heavy_cost
  linarith

end A60.Pentads
end
