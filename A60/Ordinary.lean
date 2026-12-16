import A60.Census

/-! Counting ordinary blocks, including the 5 by 7 grid. -/

noncomputable section
namespace A60.Census
open Finset

open Grid Polynomial

variable {z : ℂ} {a : Row}

theorem pass_fits (hz : IsPrimitiveRoot z 35) :
    Fits ((ordinary 35 z).keep Pass5) (plain 35 0) := by
  have hp : IsPrimitiveRoot (z^7) 5 := hz.pow (by decide) rfl
  have hh := (prime_fits (Or.inl rfl) hp).batch 7
  norm_num at hh
  apply hh.pull (slices 7 5 5)
  · exact fun a _ => weight_slices (p:=7) (m:=5) (k:=5) (by decide) (by decide) (by decide) a
  · intro a ha _ i hi
    change vanishes 5 (z^7) (slices 7 5 5 a i)
    have ht : aeval (z^7) (row 5 (slices 7 5 5 a i)) =
        aeval (z^7) (row 5 (fun _ => 0)) :=
      (prime_row_iff (by decide) hp _ _).mpr (by simpa using ha.2 i hi)
    simpa [vanishes,row_value] using ht
  · exact fun a _ _ hu => small_slices (p:=7) (m:=5) (k:=5) (by decide) (by decide) (by decide) hu
  · exact fun x _ _ y _ _ he => read_slices (p:=7) (m:=5) (k:=5)
      (by decide) (by decide) (by decide) fun i hi => congrFun he ⟨i,hi⟩

theorem pass_weight (h : Pass5 a) : 5 ∣ weight 35 a := by
  rw [weight_slices (p:=7) (m:=5) (k:=5) (by decide) (by decide) (by decide)]
  apply dvd_sum
  intro i hi
  rw [weight,sum_congr rfl (g:=fun _ => (slices 7 5 5 a i 0).natAbs)
    (fun j hj => congrArg Int.natAbs (h i (mem_range.mp hi) j (mem_range.mp hj)))]
  simp

theorem line_stats (h : Line7 a) : weight 35 a = 7 ∧ Small 35 a := by
  obtain ⟨j,hj,s,hs,h⟩ := h
  have h₁ := (signs_mem _).mp hs
  constructor
  · rw [weight_slices (p:=7) (m:=5) (k:=5) (by decide) (by decide) (by decide)]
    have hh (i) (hi : i ∈ range 7) : weight 5 (slices 7 5 5 a i) = 1 := by
      rw [shifted_weight _ hj s 0 (by simpa using h i (mem_range.mp hi))]
      omega
    rw [sum_congr rfl hh]
    simp
  · apply small_slices (p:=7) (m:=5) (k:=5) (by decide) (by decide) (by decide)
    intro i hi k hk
    rw [h i hi k hk]
    split <;> omega

theorem cross_weight (h : Cross a) : weight 35 a = 10 := by
  obtain ⟨j,hj,s,hs,r,hr,h⟩ := h
  have h₁ := (signs_mem _).mp hs
  rw [weight_slices (p:=7) (m:=5) (k:=5) (by decide) (by decide) (by decide)]
  have hh (i) (hi : i ∈ range 7) : weight 5 (slices 7 5 5 a i) =
      1 + (if i = r then 3 else 0) := by
    rw [shifted_weight _ hj s (-(if i = r then s else 0)) (by
      simpa only [sub_eq_add_neg] using h i (mem_range.mp hi))]
    split_ifs <;> omega
  rw [sum_congr rfl hh,sum_add_distrib]
  simp [hr]

theorem line_cap : Cap Line7 (readRow 35) 10 := by
  apply Cap.witness (range 5 ×ˢ signs) (by norm_num [signs])
    (fun a i => ∀ x, x < 7 → ∀ y, y < 5 → slices 7 5 5 a x y =
      if y = i.1 then i.2 else 0)
  · rintro a ⟨j,hj,s,hs,h⟩
    exact ⟨(j,s),mem_product.mpr ⟨mem_range.mpr hj,hs⟩,h⟩
  · intro _ _ x _ hx y _ hy
    apply read_slices (p:=7) (m:=5) (k:=5) (by decide) (by decide) (by decide)
    exact fun i hi => read_eq.mpr fun j hj => (hx i hi j hj).trans (hy i hi j hj).symm

theorem cross_cap : Cap Cross (readRow 35) 70 := by
  apply Cap.witness (range 5 ×ˢ signs ×ˢ range 7) (by norm_num [signs])
    (fun a i => ∀ x, x < 7 → ∀ y, y < 5 → slices 7 5 5 a x y =
      (if y = i.1 then i.2.1 else 0) - (if x = i.2.2 then i.2.1 else 0))
  · rintro a ⟨j,hj,s,hs,r,hr,h⟩
    exact ⟨(j,s,r),by simp [hj,hs,hr],h⟩
  · intro _ _ x _ hx y _ hy
    apply read_slices (p:=7) (m:=5) (k:=5) (by decide) (by decide) (by decide)
    exact fun i hi => read_eq.mpr fun j hj => (hx i hi j hj).trans (hy i hi j hj).symm

end A60.Census
end

noncomputable section
namespace A60.Census
open Finset

open Grid Polynomial
variable {z : ℂ} {a : Row}

theorem split35 (hz : IsPrimitiveRoot z 35) (ha : vanishes 35 z a) (hw : weight 35 a ≤ 10) :
    Pass5 a ∨ Line7 a ∨ Cross a := by
  have he := eval_slices (p:=7) (m:=5) (k:=5) (by decide) (by decide) (by decide) hz a
  rw [weight_slices (p:=7) (m:=5) (k:=5) (by decide) (by decide) (by decide)] at hw
  rcases ordinary_short hz _ hw (he.symm.trans ha) with h|⟨j,hj,s,hs,h|h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨j,hj,s,(signs_mem s).mpr hs,h⟩)
  · exact Or.inr (Or.inr ⟨j,hj,s,(signs_mem s).mpr hs,h⟩)

theorem fits35 (hz : IsPrimitiveRoot z 35) : Fits (ordinary 35 z) (plain 35) := by
  have hc := pass_fits hz
  constructor
  · exact fun _ hx _ hy => zeros hx.2 hy.2
  · intro a ha hh
    change weight 35 a ≤ 10 at hh
    rcases split35 hz ha hh with h|h|h
    · exact hc.gap a ⟨ha,h⟩ hh
    · exact Or.inr (Or.inr (line_stats h).1.ge)
    · exact Or.inr (Or.inr (le_trans (by decide : 7 ≤ 10) (cross_weight h).ge))
  · intro a ha hh
    change weight 35 a < 10 at hh
    rcases split35 hz ha hh.le with h|h|h
    · exact hc.units a ⟨ha,h⟩ hh
    · exact (line_stats h).2
    · exact False.elim (hh.ne (cross_weight h))
  · intro k hk hk'
    have hh (a) (ha : (ordinary 35 z).level k a) :
        ((ordinary 35 z).keep Pass5).level k a ∨ (Line7 a ∧ k = 7) ∨ (Cross a ∧ k = 10) := by
      rcases split35 hz ha.1 (ha.2.trans_le hk') with ht|ht|ht
      · exact Or.inl ⟨⟨ha.1,ht⟩,ha.2⟩
      · exact Or.inr (Or.inl ⟨ht,ha.2.symm.trans (line_stats ht).1⟩)
      · exact Or.inr (Or.inr ⟨ht,ha.2.symm.trans (cross_weight ht)⟩)
    by_cases he : k = 7
    · subst k
      refine line_cap.mono ?_ (by norm_num [Size.limit,plain])
      intro a ha
      rcases hh a ha with ht|ht|ht
      · have h := (pass_weight ht.1.2).trans (dvd_of_eq ht.2)
        exact False.elim ((by decide : ¬5 ∣ 7) h)
      · exact ht.1
      · exact False.elim (by have := ht.2;omega)
    by_cases ht : k = 10
    · subst k
      refine ((hc.count 10 hk hk').union cross_cap).mono ?_ (by norm_num [Size.limit,plain])
      intro a ha
      rcases hh a ha with u|u|u
      · exact Or.inl u
      · exact (he u.2).elim
      · exact Or.inr u.1
    exact ((plain_relax (by norm_num) hc).count k hk hk').mono
      (fun a ha => (hh a ha).resolve_right fun h => h.elim (fun u => he u.2)
        (fun u => ht u.2)) le_rfl

end A60.Census
end

noncomputable section
namespace A60.Census
open Finset

open Grid Polynomial

variable {n p m : ℕ} {z : ℂ}

def Factor (p n : ℕ) := p.Prime ∧ p ∣ n ∧ (11 ≤ p ∨ p ∣ n/p)

theorem prime_small (h2 : ¬2 ∣ n) (h3 : ¬3 ∣ n) (hp : p.Prime) (hd : p ∣ n) :
    p = 5 ∨ p = 7 ∨ 11 ≤ p := by
  have ht : p ≠ 2 := by rintro rfl;contradiction
  have hu : p ≠ 3 := by rintro rfl;contradiction
  by_cases hl : 11 ≤ p
  · exact Or.inr (Or.inr hl)
  interval_cases p <;> first | omega | norm_num at hp

theorem cases_odd (_hn : 0 < n) (h2 : ¬2 ∣ n) (h3 : ¬3 ∣ n) :
    (n = 1 ∨ n = 5 ∨ n = 7 ∨ n = 35) ∨ ∃ p, Factor p n := by
  by_cases he : ∃ p, Factor p n
  · exact Or.inr he
  left
  have hs (p) (hp : p.Prime) (hd : p ∣ n) : (p = 5 ∨ p = 7) ∧ ¬p ∣ n/p := by
    have hm : ¬(11 ≤ p ∨ p ∣ n/p) := fun h => he ⟨p,hp,hd,h⟩
    obtain ⟨h,h'⟩ := not_or.mp hm
    exact ⟨by have := prime_small h2 h3 hp hd;omega,h'⟩
  have one (k) (hk : k ∣ n) (h₅ : ¬5 ∣ k) (h₇ : ¬7 ∣ k) : k = 1 := by
    by_contra h
    have hd := Nat.minFac_dvd k
    have ht := (hs _ (Nat.minFac_prime h) (dvd_trans hd hk)).1
    rcases ht with ht|ht <;> rw [ht] at hd <;> contradiction
  by_cases h5 : 5 ∣ n
  · have hw := (hs 5 (by decide) h5).2
    have hk := Nat.div_dvd_of_dvd h5
    by_cases h7 : 7 ∣ n/5
    · have hd := Nat.div_dvd_of_dvd h7
      have ht := (hs 7 (by decide) (dvd_trans h7 hk)).2
      have := one _ (dvd_trans hd hk) (fun h => hw (dvd_trans h hd))
        (fun h => ht (dvd_trans h (by exact ⟨5,by omega⟩)))
      omega
    have := one _ hk hw h7
    omega
  by_cases h7 : 7 ∣ n
  · have hk := Nat.div_dvd_of_dvd h7
    have := one _ hk (fun h => h5 (dvd_trans h hk)) (hs 7 (by decide) h7).2
    omega
  exact Or.inl (one n dvd_rfl h5 h7)

theorem repeated_eval (hp : p.Prime) (hm : 0 < m) (hd : p ∣ m)
    (hz : IsPrimitiveRoot z (p*m)) (a : Row) (ha : vanishes (p*m) z a) :
    ∀ i, i < p → vanishes m (z^p) (slices p m 1 a i) := by
  have hsubs (q : ℕ) (hq : q.Prime) (h : q ∣ p) : q ∣ m := by
    rcases (Nat.dvd_prime hp).mp h with h|h
    · exact (hq.ne_one h).elim
    · exact h ▸ hd
  have he := eval_slices hp.pos hm (Nat.coprime_one_right p) hz a
  simp only [pow_one] at he
  rw [vanishes,he,residue_iff hp.pos hm hsubs hz] at ha
  exact ha

end A60.Census
end

noncomputable section
namespace A60.Census
open Finset

open Grid Polynomial
variable {n p m : ℕ} {z : ℂ}

theorem order_one (_hz : IsPrimitiveRoot z 1) : Fits (ordinary 1 z) (plain 1) := by
  apply blank
  intro a ha _
  have h : a 0 = 0 := by simpa [vanishes,row_value] using ha
  simp [weight,h]

theorem expand {p m : ℕ} (hp : Nat.Prime p) (hm : 0 < m) (hh : 11 ≤ p ∨ p ∣ m)
    (hz : IsPrimitiveRoot z (p*m)) (h : Fits (ordinary m (z^p)) (plain m)) :
    Fits (ordinary (p*m) z) (plain (p*m : ℕ)) := by
  by_cases hd : p ∣ m
  · exact cascade hp.pos hm (Nat.coprime_one_right p) h
      fun a ha _ => repeated_eval hp hm hd hz a ha
  have hc := hp.coprime_iff_not_dvd.mpr hd
  apply cascade hp.pos hm hc h
  intro a ha hw
  rw [weight_slices hp.pos hm hc] at hw
  exact ordinary_large hp (hh.resolve_right hd) hm hc hz _ hw
    ((eval_slices hp.pos hm hc hz a).symm.trans ha)

theorem ordinary_odd (hn : 0 < n) (h2 : ¬2 ∣ n) (h3 : ¬3 ∣ n) (hz : IsPrimitiveRoot z n) :
    Fits (ordinary n z) (plain n) := by
  induction n using Nat.strong_induction_on generalizing z with
  | h n ih =>
    rcases cases_odd hn h2 h3 with (rfl|rfl|rfl|rfl)|⟨p,hp,hd,h⟩
    · simpa using order_one hz
    · exact plain_relax (by norm_num) (prime_fits (Or.inl rfl) hz)
    · exact plain_relax (by norm_num) (prime_fits (Or.inr rfl) hz)
    · simpa only [Nat.cast_ofNat] using fits35 hz
    have hm := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
    have he := Nat.mul_div_cancel' hd
    have hz' : IsPrimitiveRoot z (p*(n/p)) := by rwa [he]
    have hi := ih (n/p) (Nat.div_lt_self hn hp.one_lt) hm
      (fun h => h2 (dvd_trans h (Nat.div_dvd_of_dvd hd)))
      (fun h => h3 (dvd_trans h (Nat.div_dvd_of_dvd hd)))
      (show IsPrimitiveRoot (z^p) (n/p) from hz'.pow (Nat.mul_pos hp.pos hm) rfl)
    have hh := expand hp hm h hz' hi
    rwa [he] at hh

end A60.Census
end

noncomputable section
namespace A60.Census
open Finset

open Grid Polynomial
variable {n m : ℕ} {z : ℂ}

theorem two_slices (hm : 0 < m) (hz : IsPrimitiveRoot z (2*(2*m)))
    (a : Row) (ha : vanishes (2*m) z a) :
    ∀ i, i < 2 → vanishes m (z^2) (slices 2 m 1 a i) := by
  have hsubs (q : ℕ) (_ : q.Prime) (h : q ∣ 2) : q ∣ 2*m := dvd_mul_of_dvd_left h m
  rw [vanishes,skew_split hm,residue_iff (by decide) (by omega) hsubs hz] at ha
  exact ha

theorem twist_kernel (a : Row) (ha : vanishes n z a) : vanishes n (-z) (twist a) := by
  unfold vanishes at *
  rw [← ha,row_value,row_value]
  apply sum_congr rfl
  intro i _
  simp only [twist,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
  rw [mul_comm ((-1:ℂ)^i),mul_assoc,← mul_pow,neg_mul_neg,one_mul]

theorem twist_wt (n) (a : Row) : weight n (twist a) = weight n a := by
  simp [weight,twist,Int.natAbs_mul]

theorem twist_small (n) (a : Row) (h : Small n (twist a)) : Small n a := by
  simpa [Small,twist,Int.natAbs_mul] using h

theorem twist_read {a b : Row} (h : readRow n (twist a) = readRow n (twist b)) :
    readRow n a = readRow n b := by
  apply read_eq.mpr
  exact fun i hi => mul_left_cancel₀ (pow_ne_zero i (by decide : (-1:ℤ) ≠ 0))
    (read_eq.mp h _ hi)

theorem ordinary_double (hn : 0 < n) (h3 : ¬3 ∣ n) (hz : IsPrimitiveRoot z (2*n)) :
    Fits (ordinary n z) (plain n) := by
  induction n using Nat.strong_induction_on generalizing z with
  | h n ih =>
    by_cases hd : 2 ∣ n
    · have hm : 0 < n/2 := by omega
      have he : 2*(n/2) = n := by omega
      have hz' : IsPrimitiveRoot z (2*(2*(n/2))) := by rwa [he]
      have hi := ih (n/2) (by omega) hm (fun h => h3 (dvd_trans h (Nat.div_dvd_of_dvd hd)))
        (show IsPrimitiveRoot (z^2) (2*(n/2)) from hz'.pow (by omega) rfl)
      have hh := cascade (by decide) hm (Nat.coprime_one_right 2) hi
        (fun a ha _ => two_slices hm hz' a ha)
      rwa [he] at hh
    have h := ordinary_odd hn hd h3 (neg_primitive (Nat.odd_iff.mpr (by omega)) hz)
    exact h.pull twist (fun x _ => (twist_wt n x).symm)
      (fun x hx _ => twist_kernel x hx) (fun x _ _ => twist_small n x)
      (fun _ _ _ _ _ _ => twist_read)

end A60.Census
end
