import A60.SignedGrid

/-! From the grid counts to the positive margin in each even-modulus band. -/

noncomputable section
namespace A60.Conclusion
open Finset Words Bands EvenCase Checks Loss Census

variable {N m b : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S} {sym : Bool} {s : ℚ}
open Seventy (inventory)

theorem tame {a} (h : Fits (tones w) a) (v : V (Fin m)) (hv : v ∈ short w) :
    Legal v := by
  obtain ⟨hw,hz,hn⟩ := mem_short.mp hv
  have ht : weight v = 0 ∨ weight v = 5 ∨ 7 ≤ weight v := h.gap _ hz hw
  have hh := mt weight_eq_zero.mp hn
  by_cases h₁ : weight v = 10
  · exact Or.inl h₁
  exact Or.inr ⟨by omega,h.units v hz (show weight v < 10 by omega)⟩

theorem inventory_le {a} (h : Fits (tones w) a) (k : ℕ) (hk : 0 < k) (hk' : k ≤ 10) :
    (inventory (short w) k : ℚ) ≤ a.limit k := by
  apply (h.count k hk hk').count
  · intro x hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    exact ⟨(mem_short.mp h₁).2.1,h₂⟩
  · exact Set.injOn_id _

def penalty (n s : ℚ) (sym : Bool) :=
  let a := permit n sym 3
  a.limit 5 * cost5 n s + a.limit 7 * cost7 n s + a.limit 8 * cost8 n s +
    a.limit 9 * cost9 n s + a.limit 10 * 1814400

theorem rates (n : ℚ) (hn : 27 ≤ n) (hs : s = 0 ∨ s = 1) :
    0 ≤ cost5 n s ∧ 0 ≤ cost7 n s ∧ 0 ≤ cost8 n s ∧ 0 ≤ (cost9 n s : ℚ) := by
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hn
  rcases hs with rfl|rfl <;> refine ⟨?_,?_,?_,?_⟩ <;>
    norm_num [cost5,cost7,cost8,cost9] <;> ring_nf <;> first | positivity | nlinarith [sq_nonneg x]

theorem estimate (h : Fits (tones w) (permit m sym 3)) (hm : 27 ≤ m)
    (hs : s = 0 ∨ s = 1) : combinedCost (short w) s ≤ penalty m s sym := by
  apply (tariff_bound _ (by omega) s hs (fun _ => neg_short) (tame h)).trans
  rw [Seventy.sum_tariff _ s (tame h)]
  obtain ⟨a,b,c,d⟩ := rates m (by exact_mod_cast hm) hs
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (inventory_le h 5 (by decide) (by decide)) a)
    (mul_le_mul_of_nonneg_right (inventory_le h 7 (by decide) (by decide)) b))
    (mul_le_mul_of_nonneg_right (inventory_le h 8 (by decide) (by decide)) c))
    (mul_le_mul_of_nonneg_right (inventory_le h 9 (by decide) (by decide)) d))
    (mul_le_mul_of_nonneg_right (inventory_le h 10 (by decide) (by decide)) (by norm_num))

end A60.Conclusion
end

noncomputable section
namespace A60.Conclusion
open Finset Words Bands EvenCase Checks Loss Census

def chargeCost (n s : ℚ) (sym : Bool) :=
  massF n s 8 + 2*n*|err n s| + penalty n s sym

theorem zero_margin (n : ℚ) (hn : 27 ≤ n) (sym : Bool) :
    chargeCost n 0 sym < (4*n-1) * scaleD n 0 := by
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hn
  cases sym <;>
    norm_num [chargeCost,penalty,permit,Size.limit,massF,adjust,scaleD,err,
      e0_nil,e0_1,e0_11,e0_2,cost5,cost7,cost8,cost9] <;> apply sub_pos.mp <;> ring_nf <;> positivity

theorem err_one (n : ℚ) (hn : 27 ≤ n) : 0 ≤ err n 1 := by
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hn
  rw [err,scaleD,e1_1,e1_11]
  ring_nf
  positivity

theorem first_margin (n : ℚ) (hn : 27 ≤ n) :
    chargeCost n 1 false < (4*n+1) * scaleD n 1 := by
  rw [chargeCost,abs_of_nonneg (err_one n hn)]
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hn
  norm_num [penalty,permit,Size.limit,massF,adjust,scaleD,err,
    e1_nil,e1_1,e1_11,e1_2,cost5,cost7,cost8,cost9]
  apply sub_pos.mp
  ring_nf
  positivity

theorem second_margin (n : ℚ) (hn : 34 ≤ n) :
    chargeCost n 1 true < (4*n+3) * scaleD n 1 := by
  rw [chargeCost,abs_of_nonneg (err_one n (by linarith))]
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hn
  norm_num [penalty,permit,Size.limit,massF,adjust,scaleD,err,
    e1_nil,e1_1,e1_11,e1_2,cost5,cost7,cost8,cost9]
  apply sub_pos.mp
  ring_nf
  positivity

end A60.Conclusion
end

noncomputable section
namespace A60.Conclusion
open Finset Words Bands EvenCase Checks Loss Census

variable {N m b : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S} {sym : Bool} {s : ℚ}

theorem supply (he : N%2 = 1) (h₃ : ¬3 ∣ N+1) (hb : b ≤ 1)
    (hm : 27 ≤ count N b) (hs : s = 0 ∨ s = 1)
    (hc : chargeCost (count N b) s (b == 1) < N*scaleD (count N b) s) :
    Group N b he hb s := by
  have ha := (margin (count N b) s (by exact_mod_cast (show 2 ≤ count N b by omega)) hs).2.1
  have h := bands_fit he h₃ hb
  refine ⟨8,adjust (count N b) s,N*scaleD (count N b) s,by decide,ha,?_⟩
  rw [evenWeight,if_neg (by omega)]
  exact sufficient hs (by decide : (0:ℚ) < 8) (by omega) (by omega)
    (regular (tame h)) (lt_of_le_of_lt (add_le_add le_rfl (estimate h hm hs)) hc)

theorem even_large (he : N%2 = 1) (h₃ : ¬3 ∣ N+1) (hn : 109 ≤ N)
    (hh : N%4 = 3 → 139 ≤ N) : Valid N := by
  have hm (b) (hb : b ≤ 1) : 27 ≤ count N b := by unfold count;omega
  have hpos (b) (hb : b ≤ 1) (s) (hs : s = (0:ℚ) ∨ s = 1) :
      0 ≤ scaleD (count N b) s :=
    (margin _ _ (by exact_mod_cast ((show 2 ≤ 27 by decide).trans (hm b hb))) hs).1.le
  rw [Valid,dif_pos he]
  constructor
  · let b := 1-N/2%2
    have hb : b ≤ 1 := by unfold b;omega
    have hc := hm b hb
    apply supply he h₃ hb hc (.inl rfl)
    apply (zero_margin _ (by exact_mod_cast hc) _).trans_le
    apply mul_le_mul_of_nonneg_right _ (hpos b hb _ (.inl rfl))
    have ht : 4 * count N b ≤ N+1 := by unfold count;omega
    linarith only [(show 4 * (count N b : ℚ) ≤ N+1 by exact_mod_cast ht)]
  · let b := N/2%2
    have hb : b ≤ 1 := by unfold b;omega
    have hc := hm b hb
    apply supply he h₃ hb hc (.inr rfl)
    by_cases h : b = 0
    · rw [show (b == 1) = false by simp [h]]
      apply (first_margin _ (by exact_mod_cast hc)).trans_le
      apply mul_le_mul_of_nonneg_right _ (hpos b hb _ (.inr rfl))
      exact_mod_cast (show 4*count N b+1 ≤ N by unfold count;unfold b at *;omega)
    · have h1 : b = 1 := by omega
      have ht : 34 ≤ count N b := by unfold count;unfold b at *;omega
      rw [show (b == 1) = true by simp [h1]]
      apply (second_margin _ (by exact_mod_cast ht)).trans_le
      apply mul_le_mul_of_nonneg_right _ (hpos b hb _ (.inr rfl))
      exact_mod_cast (show 4*count N b+3 ≤ N by unfold count;unfold b at *;omega)

end A60.Conclusion
end

noncomputable section
namespace A60.Conclusion
open Finset Words Bands EvenCase Checks Loss Census

variable {N m b : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S} {sym : Bool} {s : ℚ}

theorem even_valid (ha : Admissible (N+1)) (he : N%2 = 1) : Valid N := by
  by_cases h₃ : 3 ∣ N+1
  · exact Triples.three_valid ha h₃
  by_cases h₇₀ : N = 69
  · subst N;exact Seventy.valid
  by_cases h : Interaction (N+1)
  · unfold Interaction at h
    apply even_large he h₃
    · omega
    · intro hh
      omega
  exact outside_valid ha h

theorem even_law (hn : 2 ≤ N) (hc : NoCollision N) (he : N%2 = 1) : SmallLaw N :=
  (uniform_of_valid (even_valid (hc.admissible hn) he)).compress

theorem path109 : SmallLaw 109 := (uniform_of_valid
  (even_large (by decide) (by decide) (by decide) (by decide))).compress

theorem path139 : SmallLaw 139 := (uniform_of_valid
  (even_large (by decide) (by decide) (by decide) (by decide))).compress

end A60.Conclusion
end
