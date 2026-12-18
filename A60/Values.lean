import A60.Table

open A60.PathWalk

/-! The seed coefficients used in the estimates, obtained from the walk counts. -/
namespace A60.Words
open Table

theorem odd_nil (n : ℚ) :
    oddValue n (M []) = 110*n^4 - 23*n^3 + 10*n^2 - 33*n := by
  rw [oddValue, w8_nil,
    w6_nil,
    w4_nil,
    w2_nil,
    w0_nil]
  ring

theorem odd_11 (n : ℚ) :
    oddValue n (M [1,1]) = -64*n^3 - 74*n^2 + 142*n - 456 := by
  rw [oddValue, w8_11,
    w6_11,
    w4_11,
    w2_11,
    cutoff n 0 0 (M [1,1]) (by decide +kernel)]
  ring

theorem odd_1111 (n : ℚ) :
    oddValue n (M [1,1,1,1]) = 92*n^2 + 1632 := by
  rw [oddValue, w8_1111,
    w6_1111,
    w4_1111,
    cutoff n 0 2 (M [1,1,1,1]) (by decide +kernel),
    cutoff n 0 0 (M [1,1,1,1]) (by decide +kernel)]
  ring

theorem odd_111111 (n : ℚ) :
    oddValue n (M [1,1,1,1,1,1]) = -72*n - 1728 := by
  rw [oddValue, w8_111111,
    w6_111111,
    cutoff n 0 4 (M [1,1,1,1,1,1]) (by decide +kernel),
    cutoff n 0 2 (M [1,1,1,1,1,1]) (by decide +kernel),
    cutoff n 0 0 (M [1,1,1,1,1,1]) (by decide +kernel)]
  ring

theorem odd_11112 (n : ℚ) :
    oddValue n (M [1,1,1,1,2]) = -36*n - 768 := by
  rw [oddValue, w8_11112,
    w6_11112,
    cutoff n 0 4 (M [1,1,1,1,2]) (by decide +kernel),
    cutoff n 0 2 (M [1,1,1,1,2]) (by decide +kernel),
    cutoff n 0 0 (M [1,1,1,1,2]) (by decide +kernel)]
  ring

theorem odd_11111111 (n : ℚ) :
    oddValue n (M [1,1,1,1,1,1,1,1]) = 576 := by
  rw [oddValue, w8_11111111,
    cutoff n 0 6 (M [1,1,1,1,1,1,1,1]) (by decide +kernel),
    cutoff n 0 4 (M [1,1,1,1,1,1,1,1]) (by decide +kernel),
    cutoff n 0 2 (M [1,1,1,1,1,1,1,1]) (by decide +kernel),
    cutoff n 0 0 (M [1,1,1,1,1,1,1,1]) (by decide +kernel)]
  ring

theorem odd_1111112 (n : ℚ) :
    oddValue n (M [1,1,1,1,1,1,2]) = 288 := by
  rw [oddValue, w8_1111112,
    cutoff n 0 6 (M [1,1,1,1,1,1,2]) (by decide +kernel),
    cutoff n 0 4 (M [1,1,1,1,1,1,2]) (by decide +kernel),
    cutoff n 0 2 (M [1,1,1,1,1,1,2]) (by decide +kernel),
    cutoff n 0 0 (M [1,1,1,1,1,1,2]) (by decide +kernel)]
  ring

theorem odd_111122 (n : ℚ) :
    oddValue n (M [1,1,1,1,2,2]) = 144 := by
  rw [oddValue, w8_111122,
    cutoff n 0 6 (M [1,1,1,1,2,2]) (by decide +kernel),
    cutoff n 0 4 (M [1,1,1,1,2,2]) (by decide +kernel),
    cutoff n 0 2 (M [1,1,1,1,2,2]) (by decide +kernel),
    cutoff n 0 0 (M [1,1,1,1,2,2]) (by decide +kernel)]
  ring

theorem even0_nil (n : ℚ) :
    evenValue n 0 (M []) = 15888*n^4-1584*n^3+1260*n^2-2310*n := by
  rw [evenValue, w8_nil,
    w6_nil,
    w4_nil,
    w2_nil,
    w0_nil]
  ring

theorem even1_nil (n : ℚ) :
    evenValue n 1 (M []) = 15888*n^4-4016*n^3+1524*n^2-490*n+1 := by
  rw [evenValue, w8_nil,
    w6_nil,
    w4_nil,
    w2_nil,
    w0_nil]
  ring

theorem even0_1 (n : ℚ) :
    evenValue n 0 (M [1]) = 0 := by
  rw [evenValue, w8_1,
    w6_1,
    w4_1,
    w2_1,
    cutoff n 0 0 (M [1]) (by decide +kernel)]
  ring

theorem even1_1 (n : ℚ) :
    evenValue n 1 (M [1]) = -4864*n^3-2112*n^2+7840*n-7160 := by
  rw [evenValue, w8_1,
    w6_1,
    w4_1,
    w2_1,
    cutoff n 1 0 (M [1]) (by decide +kernel)]
  ring

theorem even0_11 (n : ℚ) :
    evenValue n 0 (M [1,1]) = -4864*n^3-6336*n^2+14560*n-31920 := by
  rw [evenValue, w8_11,
    w6_11,
    w4_11,
    w2_11,
    cutoff n 0 0 (M [1,1]) (by decide +kernel)]
  ring

theorem even1_11 (n : ℚ) :
    evenValue n 1 (M [1,1]) = -4864*n^3-3168*n^2+9520*n-15064 := by
  rw [evenValue, w8_11,
    w6_11,
    w4_11,
    w2_11,
    cutoff n 1 0 (M [1,1]) (by decide +kernel)]
  ring

theorem even0_2 (n : ℚ) :
    evenValue n 0 (M [2]) = -2432*n^3-2112*n^2+5600*n-6384 := by
  rw [evenValue, w8_2,
    w6_2,
    w4_2,
    w2_2,
    cutoff n 0 0 (M [2]) (by decide +kernel)]
  ring

theorem even1_2 (n : ℚ) :
    evenValue n 1 (M [2]) = -2432*n^3-528*n^2+3080*n-2296 := by
  rw [evenValue, w8_2,
    w6_2,
    w4_2,
    w2_2,
    cutoff n 1 0 (M [2]) (by decide +kernel)]
  ring

end A60.Words

noncomputable section
namespace A60.Words
open Finset Table

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem shape_plus (v : V ι) (i : ι) :
    shape (v+unit i) = atom (v i + 1).natAbs + (shape v).erase (v i).natAbs := by
  rw [shape_replace v _ i (by intro j hj; simp [unit,hj])]
  simp [unit]

theorem shape_minus (v : V ι) (i : ι) :
    shape (v-unit i) = atom (v i - 1).natAbs + (shape v).erase (v i).natAbs := by
  rw [shape_replace v _ i (by intro j hj; simp [unit,hj])]
  simp [unit]

omit [DecidableEq ι] in
theorem shape_neg (v : V ι) : shape (-v) = shape v := by simp [shape]

theorem shape_diff {i j : ι} (h : i ≠ j) :
    shape (unit i - unit j) = M [1,1] := by
  rw [shape_minus,unit_profile]
  have he : unit i j = 0 := if_neg h.symm
  rw [he]
  decide +kernel

theorem shape_double (i : ι) : shape (unit i + unit i) = M [2] := by
  rw [shape_plus,unit_profile, show unit i i = 1 by simp [unit]]
  decide +kernel

theorem shape_pair {i j : ι} (h : i ≠ j) :
    shape (unit i + unit j) = M [1,1] := by
  rw [shape_plus,unit_profile, show unit i j = 0 by simp [unit, h.symm]]
  decide +kernel

omit [Fintype ι] in
theorem unit_injective : Function.Injective (unit : ι → V ι) := by
  intro i j he
  by_contra h
  have h' := congrFun he i
  simp [unit,h] at h'

end A60.Words
end

noncomputable section
namespace A60.Words
variable {m l N : ℕ} {S : AddSubgroup ℝ}

def testVec (p : Test m l) : V (Fin m) :=
  if h : p.2.val < p.1.val then unit p.1 - unit ⟨p.2.val, by omega⟩
  else if h' : p.2.val ≤ 2*p.1.val then unit p.1 + unit ⟨p.2.val-p.1.val, by omega⟩
  else unit p.1

theorem freq_test (w : Fin m → Tone N S) (p : Test m l) :
    freq w (testVec p) = (request w p).freq := by
  unfold testVec request
  split_ifs <;> simp [Tone.sub,Tone.add]

theorem test_size (p : Test m l) :
    weight (testVec p) ≤ 2 ∧
    (charge (testVec p) = 0 ∨ charge (testVec p) = 2 ∨ (charge (testVec p) = 1 ∧ 0 < l)) := by
  unfold testVec
  split_ifs
  · refine ⟨(weight_sub _ _).trans ?_,Or.inl ?_⟩ <;> simp
  · refine ⟨(weight_add _ _).trans ?_,Or.inr (Or.inl ?_)⟩ <;> simp
  · simp; omega

theorem test_top (p : Test m l) : 0 < testVec p p.1 ∧
    ∀ j, p.1 < j → testVec p j = 0 := by
  unfold testVec
  split_ifs with h h'
  · have hn : p.1 ≠ (⟨p.2.val, by omega⟩ : Fin m) := Fin.ne_of_val_ne (by dsimp; omega)
    constructor
    · simp [unit,hn]
    · intro j hj
      have hn' : j ≠ (⟨p.2.val, by omega⟩ : Fin m) := Fin.ne_of_val_ne (by dsimp; omega)
      simp [unit,hn',ne_of_gt hj]
  · constructor
    · simp only [Pi.add_apply,unit,if_pos]
      split <;> omega
    · intro j hj
      have hn' : j ≠ (⟨p.2.val-p.1.val, by omega⟩ : Fin m) := Fin.ne_of_val_ne (by dsimp; omega)
      simp [unit,hn',ne_of_gt hj]
  · exact ⟨by simp [unit], fun _ hj => by simp [unit,ne_of_gt hj]⟩

theorem test_ne_zero (p : Test m l) : testVec p ≠ 0 := by
  intro h
  have hh := (test_top p).1
  simp [h] at hh

theorem test_ne_neg (p q : Test m l) : testVec p ≠ -testVec q := by
  intro e
  obtain ⟨hp, hp'⟩ := test_top p
  obtain ⟨hq, hq'⟩ := test_top q
  rcases lt_trichotomy p.1 q.1 with h|h|h
  · have h₀ := hp' q.1 h
    rw [e,Pi.neg_apply] at h₀
    omega
  · rw [e,h,Pi.neg_apply] at hp
    omega
  · rw [e,Pi.neg_apply,hq' p.1 h] at hp
    omega

theorem test_inj (hl : l ≤ 1) {p q : Test m l} (he : testVec p = testVec q) : p = q := by
  obtain ⟨hp, hp'⟩ := test_top p
  obtain ⟨hq, hq'⟩ := test_top q
  have eq : p.1 = q.1 := by
    rcases lt_trichotomy p.1 q.1 with h|h|h
    · rw [← he,hp' q.1 h] at hq
      omega
    · exact h
    · rw [he,hq' p.1 h] at hp
      omega
  apply testCode_injective hl
  have hc := congrArg charge he
  simp only [testVec,testCode] at he hc ⊢
  split_ifs at he hc ⊢ <;> simp only [charge_sub,charge_add,charge_unit] at hc <;>
    try omega
  · rw [congrArg unit eq] at he
    have h := congrArg Fin.val (unit_injective (sub_right_injective he))
    exact Prod.ext (congrArg Fin.val eq) (Prod.ext h rfl)
  · rw [congrArg unit eq] at he
    have h := congrArg Fin.val (unit_injective (add_left_cancel he))
    exact Prod.ext (congrArg Fin.val eq) (Prod.ext h rfl)
  · exact Prod.ext (congrArg Fin.val eq) rfl

end A60.Words
end

noncomputable section
namespace A60.Words

variable {m l N : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

/-- An odd modulus (l=0) uses only pair tests. For even moduli
    singles also occur and the parity filter is removed. -/
def FreeFour (w : Fin m → Tone N S) (l : ℕ) : Prop :=
  ∀ v, weight v ≤ 4 → (l = 0 → charge v % 2 = 0) → freq w v = 0 → v = 0

theorem FreeFour.checks (hf : FreeFour w l) (hl : l ≤ 1)
    (u : Test m l → ℚ) (r : Recipe N S) (T : ℚ) (hp : 0 < T)
    (h : r.coeff 0 + ∑ i, 2 * |r.coeff (request w i).packet - T*u i| < T) :
    RationalChecks (request w) u r T := by
  refine ⟨?_,?_,?_,hp,h⟩
  · intro i hz
    apply test_ne_zero i
    have hi := test_size i
    exact hf _ (by omega) (by omega) (by rw [freq_test]; exact Tone.vanishes_iff _ |>.mp hz)
  · intro i j he
    have hi := test_size i
    have hj := test_size j
    apply test_inj hl
    apply sub_eq_zero.mp
    refine hf _ ((weight_sub _ _).trans (by omega)) (by rw [charge_sub]; omega) ?_
    rw [freq_sub,freq_test,freq_test]
    exact (Tone.vanishes_iff _).mp he
  · intro i j he
    have hi := test_size i
    have hj := test_size j
    apply test_ne_neg i j
    apply eq_neg_of_add_eq_zero_left
    refine hf _ ((weight_add _ _).trans (by omega)) (by rw [charge_add]; omega) ?_
    rw [freq_add,freq_test,freq_test]
    exact (Tone.vanishes_iff _).mp he

theorem odd_test (p : Test m 0) :
    Accept true (charge (testVec p)) ∧
    (charge (testVec p) = 0 → shape (testVec p) = Table.M [1,1]) ∧
    ∀ d : ℚ, requested d 0 0 p = if charge (testVec p) = 0 then d else 0 := by
  have hp := test_size p
  refine ⟨by intro; omega,?_,?_⟩
  · unfold testVec
    split_ifs with h h'
    · exact fun _ => shape_diff (Fin.ne_of_val_ne (by dsimp; omega))
    · simp
    · simp
  · intro d
    unfold testVec requested
    split_ifs <;> first | rfl | simp_all

end A60.Words
end

noncomputable section
namespace A60.Words
open Multiplier Table

variable {m N : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

def oddScale (n : ℚ) := 64*n^3+74*n^2-142*n+456
def oddMass (n : ℚ) := 110*n^4-23*n^3+10*n^2-33*n

theorem odd_margin (n : ℚ) (hn : 2 ≤ n) :
    0 < oddScale n ∧ oddMass n < 2*n*oddScale n := by
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hn
  unfold oddScale oddMass
  refine ⟨?_,sub_pos.mp ?_⟩ <;> ring_nf <;> positivity

theorem odd_free_mass (hr : Covers w {0} true) :
    (oddSeed w).asRecipe.coeff 0 = oddMass m := by
  have h := hr.odd (Tone.zero N S) 0 (by simp [Tone.zero]) (by simp) (by simp [Accept])
  simp only [Tone.zero,Finset.sum_singleton,sub_zero,odd_value,charge_zero,if_true,
    shape_zero,Fintype.card_fin] at h
  rw [h]
  exact odd_nil _

theorem odd_free_moment (hr : Covers w {0} true) (i : Test m 0) :
    (oddSeed w).asRecipe.coeff (request w i).packet =
      requested (-oddScale m) 0 0 i := by
  have hi := test_size i
  obtain ⟨ha,hs,he⟩ := odd_test i
  rw [hr.odd _ _ (freq_test w i).symm hi.1 ha, Finset.sum_singleton,sub_zero,
    he,odd_value,Fintype.card_fin]
  split
  · rw [hs (by assumption),odd_11]
    unfold oddScale
    ring
  · rfl

theorem odd_free (hm : 2 ≤ m) (hn : N = 2*m) (hf : FreeFour w 0)
    (hr : Covers w {0} true) :
    RationalChecks (request w : Test m 0 → _) (requested (Checks.goal N) 0 0)
      (oddSeed w).asRecipe ((N:ℚ)*oddScale m) := by
  obtain ⟨hp, hu⟩ := odd_margin (m:ℚ) (by exact_mod_cast hm)
  have hpos : 0 < (N:ℚ) := by exact_mod_cast (by omega : 0 < N)
  apply hf.checks (by decide) _ _ _ (mul_pos hpos hp)
  have he (i : Test m 0) :
      (oddSeed w).asRecipe.coeff (request w i).packet =
        (N:ℚ)*oddScale m * requested (Checks.goal N) 0 0 i := by
    rw [odd_free_moment hr]
    unfold requested Checks.goal
    split
    · field_simp
    · simp
  simp only [he, sub_self, abs_zero, mul_zero, Finset.sum_const_zero, add_zero,
    odd_free_mass hr]
  rw [hn,Nat.cast_mul,Nat.cast_ofNat]
  exact hu

def OddSparse (w : Fin m → Tone N S) : Prop :=
  ∀ v, weight v ≤ 10 → charge v % 2 = 0 → freq w v = 0 → v = 0

theorem OddSparse.cover (h : OddSparse w) : Covers w {0} true := by
  intro v hv hc
  rw [Finset.mem_singleton]
  exact ⟨by rintro rfl; simp,h v hv (by have := hc rfl; omega)⟩

theorem OddSparse.four (h : OddSparse w) : FreeFour w 0 :=
  fun v hv hc => h v (by omega) (hc rfl)

theorem odd_sparse_valid (he : N%2 = 0) (hn : 4 ≤ N) (h33 : N ≠ 32)
    (h : OddSparse (Checks.oddList N)) : Checks.Valid N := by
  rw [Checks.Valid,dif_neg (by omega)]
  unfold Checks.Odd Checks.oddWeight
  rw [if_neg (by omega),dif_neg h33]
  exact ⟨_,odd_free (by omega) (by omega) h.four h.cover⟩

end A60.Words
end
