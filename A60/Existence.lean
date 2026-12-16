import A60.EvenBound

/-! Controlling the odd-modulus moments including neutral terms of weight eight. -/

noncomputable section
namespace A60.Conclusion
open Finset Words Bands Triples OddLines Checks Census

variable {N m : ℕ} {w : Fin m → Tone N ⊤} {v : V (Fin m)} {c : ℤ}

theorem balance_eight (hw : weight v = 8) (hc : charge v = 0)
    (hu : ∀ i, (v i).natAbs ≤ 1) (i j : Fin m) (h : i ≠ j) :
    |difference v i j| ≤ (hit v i + hit (-v) j)*576 +
      hit v i*hit (-v) j*(72*m+1728) := by
  have hs : shape v = eightShape := by
    rw [unit_shape hu,hw]
    decide +kernel
  rw [difference,odd_value,Fintype.card_fin,charge_sub,charge_sub,charge_unit,charge_unit,hc,
    if_pos (by norm_num),shape_sub _ h,hs,pair8_exact _ _ _ (hu i) (by simpa using hu j)]
  have hi : v i = 1 ∨ v i = 0 ∨ v i = -1 := by have := hu i;omega
  have hj : v j = 1 ∨ v j = 0 ∨ v j = -1 := by have := hu j;omega
  rcases hi with hi|hi|hi <;> rcases hj with hj|hj|hj <;>
    norm_num [hit,pair8,hi,hj]
  rw [abs_of_nonpos (by linarith : -(72*(m:ℚ))-1728 ≤ 0)]
  linarith

theorem balanced_cost (hw : weight v = 8) (hc : charge v = 0)
    (hu : ∀ i, (v i).natAbs ≤ 1) :
    (off fun i j => |difference v i j|) ≤ price m := by
  have h : ∑ i, hit v i = 4 := by
    have ht := hit_total v
    rw [hw,hc] at ht
    norm_num at ht
    linarith
  have h' : ∑ i, hit (-v) i = 4 := by
    have ht := hit_total (-v)
    rw [weight_neg,charge_neg,hw,hc] at ht
    norm_num at ht
    linarith
  trans ∑ i, ∑ j, ((hit v i + hit (-v) j)*576 + hit v i*hit (-v) j*(72*m+1728))
  · apply sum_le_sum
    intro i _
    apply (sum_le_sum (fun j hj => balance_eight hw hc hu i j (mem_erase.mp hj).1.symm)).trans
    apply sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
    intro j _ _
    have ha := hit_nonneg v i
    have hb := hit_nonneg (-v) j
    positivity
  · simp only [sum_add_distrib,← sum_mul,← mul_sum,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,h,h']
    unfold price
    linarith

end A60.Conclusion
end

noncomputable section
namespace A60.Conclusion
open Finset Words Bands Triples OddLines Checks Census

variable {N m : ℕ} {w : Fin m → Tone N ⊤} {v : V (Fin m)} {c : ℤ}

theorem good (h : Fits (tones w) (permit m true 3))
    (hn : v ≠ 0) (hw : weight v ≤ 10) (hz : freq w v = 0)
    (hc : charge v % 2 = 0) : Good v := by
  have hp := wt_parity v
  rcases tame h _ (mem_short.mpr ⟨hw,hz,hn⟩) with he|⟨he,hu⟩
  · exact Or.inl he
  exact Or.inr ⟨by omega,hu⟩

def allowanceOdd (n : ℚ) := 24 * (price n + 576) +
  ((2*n/5+2)^2/2 + 2*n + 36)*17280

theorem aggregate (h : Fits (tones w) (permit m true 3)) (R : Finset (V (Fin m)))
    (hr : ∀ v ∈ R, freq w v = 0 ∧ Good v) (F : V (Fin m) → ℚ)
    (h8 : ∀ v ∈ R, weight v = 8 → F v ≤ price m + 576)
    (h10 : ∀ v ∈ R, weight v = 10 → F v ≤ 17280) :
    (∑ v ∈ R, F v) ≤ allowanceOdd m := by
  have hcard (k : ℕ) (hk : 0 < k) (hk' : k ≤ 10) :
      ((R.filter fun v => weight v = k).card : ℚ) ≤ (permit m true 3).limit k := by
    apply (h.count k hk hk').count
    · intro x hx
      obtain ⟨hx,hw⟩ := mem_filter.mp hx
      exact ⟨(hr x hx).1,hw⟩
    · exact Set.injOn_id _
  trans ∑ v ∈ R, ((if weight v = 8 then price m + 576 else 0) +
      (if weight v = 10 then (17280:ℚ) else 0))
  · apply sum_le_sum
    intro v hv
    rcases (hr v hv).2 with hw|⟨hw,_⟩
    · simpa [hw] using h10 _ hv hw
    · simpa [hw] using h8 _ hv hw
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have hh := add_le_add (mul_le_mul_of_nonneg_right (hcard 8 (by decide) (by decide))
    (by unfold price;positivity : 0 ≤ price m + 576))
    (mul_le_mul_of_nonneg_right (hcard 10 (by decide) (by decide))
    (by norm_num : (0:ℚ) ≤ 17280))
  apply hh.trans
  norm_num [allowanceOdd,permit,Size.limit]

theorem cost_odd (h : Fits (tones w) (permit m true 3)) :
    totalCost w ≤ allowanceOdd m + allowanceOdd m := by
  unfold totalCost
  apply add_le_add
  · apply (add_le_add le_rfl (combine_cost _)).trans
    rw [← sum_add_distrib]
    have hg (v) (hv : v ∈ neutral w) : freq w v = 0 ∧ Good v := by
      obtain ⟨hn,hw,hz,hc⟩ := mem_neutral.mp hv
      exact ⟨hz,good h hn hw hz (by rw [hc];decide)⟩
    apply aggregate h _ hg
    · intro v hv hw
      have hu := ((hg v hv).2.resolve_left (by omega)).2
      have hc := (mem_neutral.mp hv).2.2.2
      have hv' := (le_abs_self _).trans (edge_limit (-v) (by rw [weight_neg,hw]))
      exact (add_le_add hv' (balanced_cost hw hc hu)).trans_eq (add_comm _ _)
    · intro v hv hw
      rw [past_edge _ (by rw [weight_neg,hw];decide),zero_add]
      exact (one_cost v hw (mem_neutral.mp hv).2.2.2).trans (by norm_num)
  · apply (triangle _).trans
    have hg (v) (hv : v ∈ atCharge w 2) : freq w v = 0 ∧ Good v := by
      obtain ⟨hw,hz,hc⟩ := mem_atCharge.mp hv
      have hn : v ≠ 0 := by rintro rfl;norm_num at hc
      exact ⟨hz,good h hn hw hz (by rw [hc];decide)⟩
    apply aggregate h _ hg
    · intro v hv _
      exact (signal_bound v (hg _ hv).2 (mem_atCharge.mp hv).2.2).trans (by linarith)
    · exact fun v hv hw => ten_expense _ hw (mem_atCharge.mp hv).2.2

end A60.Conclusion
end

noncomputable section
namespace A60.Conclusion
open Finset Words Bands Triples OddLines Checks Census

variable {N m : ℕ} {w : Fin m → Tone N ⊤} {v : V (Fin m)} {c : ℤ}

theorem odd_reserve (n : ℚ) (hn : 87 ≤ n) :
    oddMass n + (allowanceOdd n + allowanceOdd n) < 2*n*oddScale n := by
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hn
  apply sub_pos.mp
  unfold oddMass allowanceOdd oddScale price
  ring_nf
  positivity

theorem odd_large (he : N%2 = 0) (h₃ : ¬3 ∣ N+1) (hn : 174 ≤ N) : Valid N := by
  have h := odd_fit he h₃
  apply balance_valid he (by omega) (by omega)
  · intro v hv _ hz
    have hg : weight v = 0 ∨ weight v = 5 ∨ 7 ≤ weight v :=
      h.gap v hz (show weight v ≤ 10 by omega)
    exact weight_eq_zero.mp (by omega)
  · exact (add_le_add le_rfl (cost_odd h)).trans_lt
      (odd_reserve _ (by exact_mod_cast (show 87 ≤ N/2 by omega)))

theorem odd_all (ha : Admissible (N+1)) (he : N%2 = 0) : Valid N := by
  by_cases h₃ : 3 ∣ N+1
  · exact three_valid ha h₃
  by_cases h35 : 35 ∣ N+1
  · by_cases hh : N = 34
    · subst N;exact ThirtyFive.valid
    exact odd_large he h₃ (by omega)
  exact odd_valid ha he h35

theorem path174 : SmallLaw 174 :=
  (uniform_of_valid (odd_large (by decide) (by decide) (by decide))).compress

end A60.Conclusion
end

namespace A60

/-- Every admissible path satisfies the arithmetic conditions on the actual modes. -/
theorem arithmetic : ArithmeticGoal := by
  intro N ha
  by_cases he : N%2 = 1
  · exact Conclusion.even_valid ha he
  exact Conclusion.odd_all ha (by omega)

/-- Existence for every admissible modulus, with distinct positive times and bounded support. -/
theorem admissible_mixing {N : ℕ} (ha : Admissible (N+1)) : SmallLaw N :=
  smallLaw_of_arithmetic arithmetic ha

/-- The no-collision condition is sufficient at every path length. -/
theorem mixing_of_noCollision {N : ℕ} (hn : 2 ≤ N) (hc : NoCollision N) : SmallLaw N :=
  noCollision_suffices arithmetic hn hc

end A60
