import A60.TripleCost

/-! The full odd-moment budget for moduli divisible by three. -/

noncomputable section
namespace A60.Triples
open Words Words.Table Finset Bands Multiplier
variable {m t N : ℕ}

def bump (A : ℚ) (a b : Option (Fin t)) := if a = b then A else 0

def payment (A : ℚ) (a b : Option (Fin t)) := |extra a b + bump A a b - across t|

theorem payment_symm (A : ℚ) (a b : Option (Fin t)) : payment A a b = payment A b a := by
  simp only [payment,bump,extra,eq_comm (a:=a) (b:=b),or_comm]

theorem payment_total (e : Layout m t) (A : ℚ) :
    (off fun i j => payment A (tag e i) (tag e j)) =
    6*t*(|same t+A-across t|+|edge t-across t|) := by
  rw [tag_off e (payment A),sum_tags e (fun i => payment A i none + 3*(∑ x, payment A i (some x))),
    sum_tags e (fun i => payment A i i)]
  have he (x : Fin t) : (∑ y : Fin t, payment A (some x) (some y)) =
      |same t+A-across t| := by
    rw [sum_eq_single_of_mem x (mem_univ _)]
    · simp [payment,bump,extra]
    · intro y _ hy
      simp [payment,bump,extra,Ne.symm hy]
  simp only [he]
  simp [payment,bump,extra,nsmul_eq_mul]
  ring

def Adjusted (N t : ℕ) (e : Layout (N/2) t) (A : ℚ) : Prop :=
  let w := Checks.oddList N
  let F := (Checks.oddWeight N).asRecipe
  let G := (oddSeed w).asRecipe
  F.coeff 0 = G.coeff 0 + 3*t*A ∧
  ∀ p : Test (N/2) 0, F.coeff (request w p).packet = G.coeff (request w p).packet +
    lower (fun i j => bump A (tag e i) (tag e j)) p

theorem no_adjust (e : Layout (N/2) t) (h : N ≠ 32) (h4 : 4 ≤ N) :
    Adjusted N t e 0 := by
  simp only [Adjusted,Checks.oddWeight,if_neg (by omega : ¬N/2 < 2),dif_neg h]
  simp [lower,bump]

theorem full_error (hn : N = 6*t+2) (hm : N/2 = 3*t+1) (hf : Grid.Alone 3 (2*t+1))
    {A : ℚ} (ha : Adjusted N t (labels hm) A) (p : Test (N/2) 0) :
    let w := Checks.oddList N
    let e := labels hm
    |(Checks.oddWeight N).asRecipe.coeff (request w p).packet -
      N*(oddScale ↑(N/2:ℕ)-across t)*requested (Checks.goal N) 0 0 p| =
      lower (fun i j => payment A (tag e i) (tag e j)) p +
      upper (fun i j => |response (atCharge w 2) i j|) p := by
  dsimp only
  have hN : (N:ℚ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [ha.2 p,focus _ _ (freq_test _ p).symm (test_size p).1 (odd_test p).1,(odd_test p).2.2]
  unfold lower upper testVec
  by_cases h : p.2.val < p.1.val
  · simp only [dif_pos h,charge_sub,charge_unit,sub_self,add_zero,if_true]
    rw [zero_set hn hm hf,diff_coeff _ hm (Fin.ne_of_val_ne (by dsimp;omega))]
    unfold payment Checks.goal
    congr 1
    field_simp
    ring
  · rw [dif_neg h,dif_neg h,dif_neg h,dif_neg h,dif_pos (show p.2.val ≤ 2*p.1.val by omega)]
    simp [response,signal]

end A60.Triples
end

noncomputable section
namespace A60.Triples
open Words Words.Table Finset Bands Multiplier
variable {m t N : ℕ}

def slack (t A : ℚ) : ℚ :=
  let m := 3*t+1
  2*m*(oddScale m-across t) - (oddMass m + massAdj t + 3*t*A) -
    6*t*(|same t+A-across t|+|edge t-across t|)

theorem sufficient (hn : N = 6*t+2) (hm : N/2 = 3*t+1) (hf : Grid.Alone 3 (2*t+1))
    (ht : 4 ≤ t) {A : ℚ} (ha : Adjusted N t (labels hm) A)
    (hb : expense (response (atCharge (Checks.oddList N) 2)) < slack t A) :
    Checks.Valid N := by
  have hp : 0 < oddScale ↑(N/2:ℕ)-across t := by
    have h := (reserve t (Or.inr ht)).1
    rw [hm]
    simpa [offset,show t ≠ 1 by omega] using h
  rw [Checks.Valid,dif_neg (by omega)]
  unfold Checks.Odd
  have hN : (0:ℚ) < N := by exact_mod_cast (show 0 < N by omega)
  refine ⟨_,(all_four hn hm hf).checks (by decide) _ _ _ (mul_pos hN hp) ?_⟩
  simp only [full_error hn hm hf ha,mul_add,sum_add_distrib]
  rw [ha.1,triple_mass hn hm hf,
    lower_total (fun i j => payment A (tag (labels hm) i) (tag (labels hm) j))
      (fun i j => payment_symm _ _ _),payment_total,upper_total _ (response_symm _)]
  have hm' : (↑(N/2:ℕ):ℚ) = 3*t+1 := by exact_mod_cast hm
  have hn' : (N:ℚ) = 2*(3*t+1) := by exact_mod_cast (show N = 2*(3*t+1) by omega)
  rw [hm']
  conv_rhs => rw [hn']
  unfold slack at hb
  dsimp only at hb
  linarith

theorem ample (t : ℚ) (ht : 16 ≤ t) :
    (t*(t+1)+2*t)/2*price (3*t+1) < slack t 0 := by
  obtain ⟨x,hx,he⟩ := exists_nonneg_add_of_le ht
  rw [← he,slack]
  have ha : same (16+x) + 0 - across (16+x) ≤ 0 := by
    apply neg_nonneg.mp
    unfold same across
    ring_nf
    positivity
  have hb : edge (16+x) - across (16+x) ≤ 0 := by
    apply neg_nonneg.mp
    unfold edge across
    ring_nf
    positivity
  rw [abs_of_nonpos ha,abs_of_nonpos hb]
  unfold price oddScale oddMass massAdj same edge across
  apply sub_pos.mp
  ring_nf
  positivity

theorem triple_tail (hn : N = 6*t+2) (ht : 4 ≤ t) (hne : t ≠ 5)
    (hf : Grid.Alone 3 (2*t+1)) : Checks.Valid N := by
  have hm : N/2 = 3*t+1 := by omega
  by_cases hd : ¬11 ∣ 2*t+1 ∧ ¬13 ∣ 2*t+1
  · exact extended_valid hn ht hf hd.1 hd.2
  apply sufficient hn hm hf ht (no_adjust _ (by omega) (by omega))
  apply (charge_bound hn hm hf).trans_lt
  have hc := count_candidates hn hm hf
  let R := atCharge (Checks.oddList N) 2
  have hm' : (↑(N/2:ℕ):ℚ) = 3*t+1 := by exact_mod_cast hm
  rw [hm']
  by_cases ha : t = 6
  · have hh : (R.card : ℚ) ≤ 6 := by
      exact_mod_cast (show R.card ≤ 6 from (hc.2 (by omega)).trans (by omega))
    apply (mul_le_mul_of_nonneg_right hh (by unfold price;positivity :
      0 ≤ price (3*(t:ℚ)+1))).trans_lt
    rw [ha]
    norm_num [price,slack,oddScale,oddMass,massAdj,same,edge,across]
  have h16 : 16 ≤ t := by omega
  have h : (R.card:ℚ)*2 ≤ (t:ℚ)*(t+1)+2*t := by exact_mod_cast hc.1
  have hh : (R.card:ℚ) ≤ ((t:ℚ)*(t+1)+2*t)/2 := by linarith
  exact (mul_le_mul_of_nonneg_right hh (by unfold price;positivity)).trans_lt
    (ample _ (by exact_mod_cast h16))

theorem path38 : SmallLaw 38 := by
  apply UniformLaw.compress
  apply Checks.uniform_of_valid
  apply triple_tail (t:=6) rfl (by decide) (by decide)
  intro l hl hd
  have h : l = 13 := ((show Nat.Prime 13 by decide).dvd_iff_eq hl.ne_one).mp hd |>.symm
  omega

end A60.Triples
end
