import A60.Light

/-! Polynomial reserves for signed five-term lines. -/

noncomputable section
namespace A60.Pentads
open Words Words.Table Finset EvenCase Multiplier Bands
variable {m N t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

def margin5 (n t s N : ℚ) :=
  N*scaleD n s - (massF n s 4 + t*(2*evenValue n s five) +
     (2*n*|err n s| + (lightCost n t s + heavy_cost t)))

def D0 (n t N : ℚ) :=
  N*(4864*n^3+6336*n^2-14560*n+31920) -
  ((15888*n^4-1584*n^3+1260*n^2-2310*n) +
  (2432*n^3+4224*n^2-8960*n+25536)/8*(2*n+16)
    + 5*t*(2*|6336*n^2-10080*n+60480-241920*(t-1)|)
    + (n-5*t)*2*|t*(-241920)| + heavy_cost t)

def D1 (n t N : ℚ) :=
  N*(4864*n^3+3168*n^2-9520*n+15064) -
  ((15888*n^4-4016*n^3+1524*n^2-490*n+1) +
  (2432*n^3+2640*n^2-6440*n+12768)/8*(2*n+16) - t*188160
    + 2*n*|1056*n^2-1680*n+7904|
    + 5*t*(4*(|80640*(t-1)-80640|+|80640*(t-1)+6336*n^2-10080*n+70896|)
      + (5*t-5)*2*|80640*(t-2)-147840|
      + (n-5*t)*2*|80640*(t-1)-73920| +
      2*(|40320*(t-1)-87360| + |6336*n^2-10080*n+31920-201600*(t-1)|))
    + (n-5*t)*(5*t*2*|80640*(t-1)-73920|+(n-5*t-1)*2*|80640*t|+
      2*(|40320*t|+|t*(-201600)|)) + heavy_cost t)

set_option maxHeartbeats 1000000 in
theorem evaluate0 (n t N : ℚ) : margin5 n t 0 N = D0 n t N := by
  simp only [margin5,massF,err,adjust,scaleD,e0_nil,e0_1,e0_11,e0_2,lightCost,
    freeRow,fullRow,loopFree,loopFull,freePair,halfPair,acrossPair,withinPair,
    doubleFree,freeCost,doubleCost,hitCost,outside,half,both,opposite,five,
    full_111,full_11122,full_1112,full_11113,full_1111,full_11112,
    full_11111,full_111111,full_1111111,full_111112,D0]
  ring_nf
  simp only [abs_zero]
  ring

end A60.Pentads
end

noncomputable section
namespace A60.Pentads
open Words Words.Table Finset EvenCase Multiplier Bands
variable {m N t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

set_option maxHeartbeats 1000000 in
theorem evaluate1 (n t N : ℚ) : margin5 n t 1 N = D1 n t N := by
  simp only [margin5,massF,err,adjust,scaleD,e1_nil,e1_1,e1_11,e1_2,lightCost,
    freeRow,fullRow,loopFree,loopFull,freePair,halfPair,acrossPair,withinPair,
    doubleFree,freeCost,doubleCost,hitCost,outside,half,both,opposite,five,
    full_111,full_11122,full_1112,full_11113,full_1111,full_11112,
    full_11111,full_111111,full_1111111,full_111112,D1]
  ring_nf

end A60.Pentads
end

noncomputable section
namespace A60.Pentads
open Words Words.Table Finset EvenCase Multiplier Bands
variable {m N t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

theorem margin0a (t : ℕ) (ht : 1 ≤ t) :
    0 < margin5 (5*t) t 0 (20*t-1) := by
  rw [evaluate0]
  obtain ⟨x,hx,h⟩ := exists_nonneg_add_of_le (show (1:ℚ) ≤ t by exact_mod_cast ht)
  rw [← h]
  unfold D0 heavy_cost
  ring_nf
  simp (disch := positivity) only [abs_of_nonneg]
  ring_nf
  positivity

theorem margin0b (t : ℕ) (ht : 1 ≤ t) :
    0 < margin5 (5*t+2) t 0 (20*t+9) := by
  rw [evaluate0]
  obtain ⟨x,hx,h⟩ := exists_nonneg_add_of_le (show (1:ℚ) ≤ t by exact_mod_cast ht)
  rw [← h]
  unfold D0 heavy_cost
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1+x),abs_neg,abs_of_pos (by decide : (0:ℚ)<241920)]
  ring_nf
  simp (disch := positivity) only [abs_of_nonneg]
  ring_nf
  positivity

end A60.Pentads
end

noncomputable section
namespace A60.Pentads
open Words Words.Table Finset EvenCase Multiplier Bands
variable {m N t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

set_option maxHeartbeats 950000 in
theorem margin1b (t : ℕ) (ht : 2 ≤ t) :
    0 < margin5 (5*t+2) t 1 (20*t+9) := by
  rw [evaluate1]
  by_cases h : t ≤ 3
  · interval_cases t <;> norm_num [D1,heavy_cost]
  obtain ⟨x,hx,he⟩ := exists_nonneg_add_of_le (show (4:ℚ) ≤ t by exact_mod_cast (by omega : 4 ≤ t))
  rw [← he]
  unfold D1 heavy_cost
  rw [show |(4+x)*(-201600)| = (4+x)*201600 by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4+x),abs_neg,abs_of_pos (by decide : (0:ℚ)<201600)]]
  ring_nf
  simp (disch := positivity) only [abs_of_nonneg]
  ring_nf
  positivity

set_option maxHeartbeats 950000 in
theorem margin1c (t : ℕ) (ht : 1 ≤ t) :
    0 < margin5 (5*t+4) t 1 (20*t+19) := by
  rw [evaluate1]
  by_cases h : t ≤ 3
  · interval_cases t <;> norm_num [D1,heavy_cost]
  obtain ⟨x,hx,he⟩ := exists_nonneg_add_of_le (show (4:ℚ) ≤ t by exact_mod_cast (by omega : 4 ≤ t))
  rw [← he]
  unfold D1 heavy_cost
  rw [show |(4+x)*(-201600)| = (4+x)*201600 by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4+x),abs_neg,abs_of_pos (by decide : (0:ℚ)<201600)]]
  ring_nf
  simp (disch := positivity) only [abs_of_nonneg]
  ring_nf
  positivity

end A60.Pentads
end

noncomputable section
namespace A60.Pentads
open Words Words.Table Finset EvenCase Multiplier Bands
variable {m N t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

theorem Family.enough5 (e : Family w t) {s : ℚ} (hp : 0 < margin5 m t s N) :
    Enough w s 4 := e.enough s 4 (sub_pos.mp hp)

theorem reserve0 {k : ℕ} (hn : N+1 = 2*(5*k)) (hm : m = Checks.count N (1-N/2%2))
    (ht : t = m/5) (hl : 5 ≤ m) : 0 < margin5 m t 0 N := by
  unfold Checks.count at hm
  by_cases he : k % 2 = 0
  · have hm' : (m:ℚ) = 5*t := by exact_mod_cast (by omega : m = 5*t)
    have hn' : (N:ℚ) = 20*t-1 := eq_sub_iff_add_eq.mpr (by exact_mod_cast (by omega : N+1 = 20*t))
    rw [hm',hn']
    exact margin0a _ (by omega)
  · have hm' : (m:ℚ) = 5*t+2 := by exact_mod_cast (by omega : m = 5*t+2)
    have hn' : (N:ℚ) = 20*t+9 := by exact_mod_cast (by omega : N = 20*t+9)
    rw [hm',hn']
    exact margin0b _ (by omega)

theorem reserve1 {k : ℕ} (hn : N+1 = 2*(5*k)) (hm : m = Checks.count N (N/2%2))
    (ht : t = m/5) (hl : 5 ≤ m) (hk : k ≠ 3) : 0 < margin5 m t 1 N := by
  unfold Checks.count at hm
  by_cases he : k % 2 = 0
  · have hm' : (m:ℚ) = 5*t+4 := by exact_mod_cast (by omega : m = 5*t+4)
    have hn' : (N:ℚ) = 20*t+19 := by exact_mod_cast (by omega : N = 20*t+19)
    rw [hm',hn']
    exact margin1c _ (by omega)
  · have hm' : (m:ℚ) = 5*t+2 := by exact_mod_cast (by omega : m = 5*t+2)
    have hn' : (N:ℚ) = 20*t+9 := by exact_mod_cast (by omega : N = 20*t+9)
    rw [hm',hn']
    exact margin1b _ (by omega)

open Checks
theorem five_valid {k : ℕ} (hn : N+1 = 2*(5*k)) (hf : Grid.Apart 5 k) :
    Valid N := by
  have he : N%2 = 1 := by omega
  rw [Valid,dif_pos he]
  constructor
  · have hb : 1-N/2%2 ≤ 1 := by omega
    let e := of_band hn he hb hf
    have hm : 2 ≤ count N (1-N/2%2) := by unfold count;omega
    by_cases hl : count N (1-N/2%2) < 5
    · exact small_group e.joint hm (Or.inl rfl) hl
    exact joint_group e.joint (Or.inl rfl) hm (Or.inl rfl) (by decide : (0:ℚ)<4)
      (e.enough5 (reserve0 hn rfl rfl (by omega)))
  · have hb : N/2%2 ≤ 1 := by omega
    let e := of_band hn he hb hf
    have hm : 2 ≤ count N (N/2%2) := by unfold count;omega
    by_cases hl : count N (N/2%2) < 5
    · exact small_group e.joint hm (Or.inr rfl) hl
    have hk : k ≠ 3 := by rintro rfl;have := hf 3 (by decide) (by decide);omega
    exact joint_group e.joint (Or.inl rfl) hm (Or.inr rfl) (by decide : (0:ℚ)<4)
      (e.enough5 (reserve1 hn rfl rfl (by omega) hk))

theorem five_law {k : ℕ} (hn : N+1 = 2*(5*k)) (hf : Grid.Apart 5 k) : SmallLaw N :=
  (uniform_of_valid (five_valid hn hf)).compress

theorem path19 : SmallLaw 19 := by
  apply five_law (k := 2) rfl
  intro p hp hd
  exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd)

theorem path49 : SmallLaw 49 := by
  apply five_law (k := 5) rfl
  intro p hp hd
  exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd))

end A60.Pentads
end
