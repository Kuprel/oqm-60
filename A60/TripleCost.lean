import A60.TripleCounts

/-! Bounding all the sum moments produced by a short relation of charge two. -/

noncomputable section
namespace A60.Triples
open Words Words.Table Finset Bands
variable {m t N : ℕ}

theorem wt_minus (v : V (Fin m)) (i : Fin m) :
    weight (v-unit i) + (v i).natAbs = weight v + (v i - 1).natAbs := by
  unfold weight
  rw [← add_sum_erase _ (fun j => ((v-unit i) j).natAbs) (mem_univ i),
    ← add_sum_erase _ (fun j => (v j).natAbs) (mem_univ i)]
  have h : ∑ j ∈ univ.erase i, ((v-unit i) j).natAbs = ∑ j ∈ univ.erase i, (v j).natAbs :=
    sum_congr rfl fun j hj => by simp [unit,(mem_erase.mp hj).1]
  rw [h]
  simp [unit]
  omega

theorem wt_plus (v : V (Fin m)) (i : Fin m) :
    weight (v+unit i) + (v i).natAbs = weight v + (v i + 1).natAbs := by
  have h := wt_minus (-v) i
  rw [show -v-unit i = -(v+unit i) by abel,weight_neg,weight_neg,Pi.neg_apply] at h
  omega

theorem leading (s : ℚ) (k : ℕ) (v : V (Fin m)) (hv : k ≤ weight v) :
    |((step s)^k : Op (Fin m)) delta v| ≤ (k.factorial : ℚ) := by
  induction k generalizing v with
  | zero =>
    simp only [pow_zero,Module.End.one_apply,delta]
    split <;> norm_num
  | succ k ih =>
    by_cases ht : k+1 < weight v
    · rw [step_vanish s _ _ ht,abs_zero];positivity
    have he : weight v = k+1 := by omega
    rw [pow_succ',Module.End.mul_apply,step_apply,step_vanish s k v (by omega),mul_zero,zero_add]
    apply (abs_sum_le_sum_abs _ _).trans
    rw [Nat.factorial_succ,Nat.cast_mul,← he,weight,Nat.cast_sum,sum_mul]
    apply sum_le_sum
    intro i _
    have ha := wt_plus v i
    have hb := wt_minus v i
    rcases lt_trichotomy (v i) 0 with hi|hi|hi
    · rw [step_vanish s k (v-unit i) (by omega),add_zero]
      apply (ih (v+unit i) (by omega)).trans
      exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ (v i).natAbs by omega))
    · rw [step_vanish s k (v-unit i) (by omega),step_vanish s k (v+unit i) (by omega)]
      simp [hi]
    · rw [step_vanish s k (v+unit i) (by omega),zero_add]
      apply (ih (v-unit i) (by omega)).trans
      exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ (v i).natAbs by omega))

theorem odd_outer (v : V (Fin m)) (hv : 8 ≤ weight v) :
    oddOp delta v = (if charge v = 0 then walks m 0 8 (shape v)/70 else 0) := by
  have h := shape_sum v
  rw [odd_value,Fintype.card_fin,oddValue,cutoff _ _ 6 _ (by omega),cutoff _ _ 4 _ (by omega),
    cutoff _ _ 2 _ (by omega),cutoff _ _ 0 _ (by omega)]
  simp

theorem edge_limit (v : V (Fin m)) (hv : 8 ≤ weight v) : |oddOp delta v| ≤ 576 := by
  rw [odd_outer _ hv]
  split
  · have h := leading 0 8 v hv
    rw [step_walks,Fintype.card_fin] at h
    rw [abs_div,abs_of_pos (by norm_num : (0:ℚ) < 70)]
    norm_num [Nat.factorial] at h
    linarith
  · norm_num

theorem past_edge (v : V (Fin m)) (hv : 8 < weight v) : oddOp delta v = 0 := by
  rw [odd_outer _ hv.le,cutoff _ _ 8 _ (by rwa [shape_sum])]
  simp

end A60.Triples
end

noncomputable section
namespace A60.Triples
open Words Words.Table Finset Bands
variable {m t N : ℕ}

def upper (f : Fin m → Fin m → ℚ) (p : Test m 0) : ℚ :=
  if h : p.2.val < p.1.val then 0 else f p.1 ⟨p.2.val-p.1.val, by omega⟩

def doubleCount (i j : Fin m) (a : ℚ) := if i = j then 2*a else a

def expense (f : Fin m → Fin m → ℚ) := ∑ i, ∑ j, doubleCount i j |f i j|

theorem upper_row (f : Fin m → Fin m → ℚ) (i : Fin m) :
    (∑ j : Fin (2*i.val+1+0), upper f ⟨i,j⟩) =
      (∑ j : Fin (2*i.val+1+0), lower f ⟨i,j⟩) + f i i := by
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  have h₁ : upper f ⟨i,Fin.last (2*i.val)⟩ = f i i := by
    rw [upper,dif_neg (by dsimp;omega)]
    congr 1
    ext
    dsimp
    omega
  have h₂ : lower f ⟨i,Fin.last (2*i.val)⟩ = 0 := by
    rw [lower,dif_neg (by dsimp;omega)]
  rw [h₁,h₂,add_zero]
  congr 1
  let g (x : Fin (2*i.val)) := upper f ⟨i,x.castSucc⟩
  let h (x : Fin (2*i.val)) := lower f ⟨i,x.castSucc⟩
  have he (F : Fin (2*i.val) → ℚ) : (∑ x, F x) =
      ∑ x : Fin (i.val+i.val), F (Fin.cast (two_mul i.val).symm x) :=
    (finCongr (two_mul i.val).symm).sum_comp F |>.symm
  change (∑ x, g x) = ∑ x, h x
  rw [he g,he h,Fin.sum_univ_add,Fin.sum_univ_add,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  dsimp only [g,h,upper,lower]
  rw [dif_pos (by dsimp;omega),dif_neg (by dsimp;omega),
    dif_pos (by dsimp;omega),dif_neg (by dsimp;omega),zero_add,add_zero (M:=ℚ)]
  congr 1
  ext
  dsimp
  omega

theorem upper_total (f : Fin m → Fin m → ℚ) (hs : ∀ i j, f i j = f j i) :
    (∑ p : Test m 0, 2 * upper (fun i j => |f i j|) p) = expense f := by
  let g := fun i j => |f i j|
  have h := lower_total g (fun i j => congrArg abs (hs i j))
  rw [← mul_sum,Fintype.sum_sigma,off_eq] at h
  rw [← mul_sum,Fintype.sum_sigma]
  simp only [upper_row,sum_add_distrib]
  have he (i : Fin m) : (∑ j, doubleCount i j |f i j|) = (∑ j, g i j) + g i i := by
    rw [← add_sum_erase _ (fun j => doubleCount i j |f i j|) (mem_univ i),
      ← add_sum_erase _ (g i) (mem_univ i)]
    have hh : (∑ j ∈ univ.erase i, doubleCount i j |f i j|) = ∑ j ∈ univ.erase i, g i j :=
      sum_congr rfl fun j hj => if_neg (Ne.symm (mem_erase.mp hj).1)
    rw [hh,doubleCount,if_pos rfl]
    unfold g
    ring
  rw [expense]
  simp only [he,sum_add_distrib]
  unfold g at *
  linarith

def signal (v : V (Fin m)) (i j : Fin m) := oddOp delta (unit i+unit j-v)

def response (R : Finset (V (Fin m))) (i j : Fin m) := ∑ v ∈ R, signal v i j

theorem response_symm (R : Finset (V (Fin m))) (i j : Fin m) : response R i j = response R j i := by
  simp only [response,signal,add_comm (unit i) (unit j)]

theorem triangle (R : Finset (V (Fin m))) :
    expense (response R) ≤ ∑ v ∈ R, expense (signal v) := by
  unfold expense response
  rw [sum_comm (s:=R)]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm (s:=R)]
  apply sum_le_sum
  intro j _
  have h := abs_sum_le_sum_abs (fun v => signal v i j) R
  by_cases he : i = j
  · simp only [doubleCount,if_pos he,← mul_sum]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  · simp only [doubleCount,if_neg he]
    exact h

end A60.Triples
end

noncomputable section
namespace A60.Triples
open Words Words.Table Finset Bands
variable {m t N : ℕ}

def hit (v : V (Fin m)) (i : Fin m) : ℚ := ↑(max (v i) 0)

theorem hit_nonneg (v : V (Fin m)) (i : Fin m) : 0 ≤ hit v i :=
  by unfold hit; exact_mod_cast (le_max_right (v i) 0)

theorem hit_ge (v : V (Fin m)) (i : Fin m) (a : ℕ) (ha : (a:ℤ) ≤ v i) :
    (a:ℚ) ≤ hit v i := by
  unfold hit
  exact_mod_cast ha.trans (le_max_left _ 0)

theorem hit_total (v : V (Fin m)) :
    2 * ∑ i, hit v i = (weight v : ℚ) + charge v := by
  have h : 2 * ∑ i, max (v i) 0 = (weight v : ℤ) + charge v := by
    rw [weight,charge,mul_sum,Nat.cast_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by omega
  unfold hit
  exact_mod_cast h

theorem test_weight (v : V (Fin m)) (i j : Fin m) :
    weight (unit i+unit j-v) + (v i).natAbs + (v j-unit i j).natAbs =
      weight v + (v i-1).natAbs + (v j-unit i j-1).natAbs := by
  rw [← weight_neg,neg_sub,← sub_sub]
  have h₁ := wt_minus v i
  have h₂ := wt_minus (v-unit i) j
  rw [Pi.sub_apply] at h₂
  omega

theorem ten_entry (v : V (Fin m)) (hw : weight v = 10) (i j : Fin m) :
    doubleCount i j |signal v i j| ≤
      (hit v i * hit v j - (if i = j then hit v i else 0)) * 576 := by
  have h := test_weight v i j
  have hb : 8 ≤ weight (unit i+unit j-v) := by omega
  have he := edge_limit _ hb
  have hp := hit_nonneg v i
  have hq := hit_nonneg v j
  unfold signal doubleCount
  by_cases hij : i = j
  · subst j
    simp only [if_true,show unit i i = 1 by simp [unit]] at h ⊢
    by_cases h₂ : 2 ≤ v i
    · have h2 : 2 ≤ hit v i := by simpa using hit_ge v i 2 h₂
      nlinarith
    · rw [past_edge _ (by omega),abs_zero]
      have h' : hit v i = 0 ∨ hit v i = 1 := by
        have ha : max (v i) 0 = 0 ∨ max (v i) 0 = 1 := by omega
        rcases ha with h'|h' <;> simp [hit,h']
      rcases h' with h'|h' <;> norm_num [h']
  · rw [if_neg hij,if_neg hij,sub_zero]
    rw [show unit i j = 0 from if_neg (Ne.symm hij)] at h
    by_cases ht : 8 < weight (unit i+unit j-v)
    · rw [past_edge _ ht,abs_zero];positivity
    · have hi : 1 ≤ hit v i := by simpa using hit_ge v i 1 (by omega)
      have hj : 1 ≤ hit v j := by simpa using hit_ge v j 1 (by omega)
      nlinarith

theorem ten_expense (v : V (Fin m)) (hw : weight v = 10) (hc : charge v = 2) :
    expense (signal v) ≤ 17280 := by
  have h : ∑ i, hit v i = 6 := by
    have h := hit_total v
    rw [hw,hc] at h
    norm_num at h
    linarith
  refine (sum_le_sum (fun i _ => sum_le_sum fun j _ => ten_entry v hw i j)).trans ?_
  simp only [← sum_mul,sum_sub_distrib,← mul_sum,h,sum_ite_eq,mem_univ,if_true]
  norm_num

end A60.Triples
end

noncomputable section
namespace A60.Triples
open Words Words.Table Finset Bands
variable {m t N : ℕ}

def eightShape := M [1,1,1,1,1,1,1,1]

def pair8 (m : ℕ) (x y : ℤ) : ℤ :=
  if x = 1 ∧ y = 1 then -72*(m:ℤ)-1728
  else if x = 1 ∨ y = 1 then (if x = 0 ∨ y = 0 then 576 else 288) else 0

def diag8 (x : ℤ) : ℤ := if x = 1 then 576 else 0

theorem odd_far (n : ℚ) (L : Shape) (hw : 8 < L.sum) : oddValue n L = 0 := by
  rw [oddValue,cutoff _ _ 8 _ hw,cutoff _ _ 6 _ (by omega),
    cutoff _ _ 4 _ (by omega),cutoff _ _ 2 _ (by omega),cutoff _ _ 0 _ (by omega)]
  ring

theorem pair8_exact (m : ℕ) (x y : ℤ) (hx : x.natAbs ≤ 1) (hy : y.natAbs ≤ 1) :
    oddValue m (pairShift eightShape x y) = (pair8 m x y : ℚ) := by
  have hx' : x = 1 ∨ x = 0 ∨ x = -1 := by omega
  have hy' : y = 1 ∨ y = 0 ∨ y = -1 := by omega
  rcases hx' with rfl|rfl|rfl <;> rcases hy' with rfl|rfl|rfl
  · rw [show pairShift eightShape (1) (1) = M [1,1,1,1,1,1] by decide +kernel,odd_111111]
    norm_num [pair8]
  · rw [show pairShift eightShape (1) (0) = M [1,1,1,1,1,1,1,1] by decide +kernel,odd_11111111]
    norm_num [pair8]
  · rw [show pairShift eightShape (1) (-1) = M [1,1,1,1,1,1,2] by decide +kernel,odd_1111112]
    norm_num [pair8]
  · rw [show pairShift eightShape (0) (1) = M [1,1,1,1,1,1,1,1] by decide +kernel,odd_11111111]
    norm_num [pair8]
  · rw [odd_far _ _ (by decide +kernel)]
    norm_num [pair8]
  · rw [odd_far _ _ (by decide +kernel)]
    norm_num [pair8]
  · rw [show pairShift eightShape (-1) (1) = M [1,1,1,1,1,1,2] by decide +kernel,odd_1111112]
    norm_num [pair8]
  · rw [odd_far _ _ (by decide +kernel)]
    norm_num [pair8]
  · rw [odd_far _ _ (by decide +kernel)]
    norm_num [pair8]

theorem diag8_exact (m : ℕ) (x : ℤ) (hx : x.natAbs ≤ 1) :
    oddValue m (dblShift eightShape x) = (diag8 x : ℚ) := by
  have hx' : x = 1 ∨ x = 0 ∨ x = -1 := by omega
  rcases hx' with rfl|rfl|rfl
  · rw [show dblShift eightShape 1 = M [1,1,1,1,1,1,1,1] by decide +kernel,odd_11111111]
    norm_num [diag8]
  · rw [odd_far _ _ (by decide +kernel)];norm_num [diag8]
  · rw [odd_far _ _ (by decide +kernel)];norm_num [diag8]

theorem signal8 (v : V (Fin m)) (hw : weight v = 8) (hc : charge v = 2)
    (hu : ∀ i, (v i).natAbs ≤ 1) (i j : Fin m) :
    signal v i j = (↑(if i = j then diag8 (v i) else pair8 m (v i) (v j)) : ℚ) := by
  have hs : shape v = eightShape := by
    rw [unit_shape hu,hw]
    decide +kernel
  rw [signal,odd_value,Fintype.card_fin,charge_sub,charge_add,charge_unit,charge_unit,hc,
    if_pos (by norm_num)]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl,shape_dbl,hs,diag8_exact _ _ (hu i)]
  · rw [if_neg h,shape_add _ h,hs,pair8_exact _ _ _ (hu i) (hu j)]

end A60.Triples
end

noncomputable section
namespace A60.Triples
open Words Words.Table Finset Bands
variable {m t N : ℕ}

theorem eight_entry (v : V (Fin m)) (hw : weight v = 8) (hc : charge v = 2)
    (hu : ∀ i, (v i).natAbs ≤ 1) (i j : Fin m) :
    doubleCount i j |signal v i j| ≤
      (hit v i + hit v j)*576 + hit v i*hit v j*(72*m+1728) := by
  rw [signal8 _ hw hc hu]
  have hi : v i = 1 ∨ v i = 0 ∨ v i = -1 := by have := hu i;omega
  have hj : v j = 1 ∨ v j = 0 ∨ v j = -1 := by have := hu j;omega
  by_cases h : i = j
  · subst j
    rcases hi with hi|hi|hi <;> norm_num [hi,hit,diag8,doubleCount]
    positivity
  · rcases hi with hi|hi|hi <;> rcases hj with hj|hj|hj <;>
      norm_num [doubleCount,h,hit,pair8,hi,hj]
    rw [abs_of_nonpos (by linarith : -(72*(m:ℚ))-1728 ≤ 0)]
    linarith

def price (m : ℚ) := 10*m*576 + 25*(72*m+1728)

theorem signal_bound (v : V (Fin m)) (hg : Good v) (hc : charge v = 2) :
    expense (signal v) ≤ price m := by
  rcases hg with hw|⟨hw,hu⟩
  · apply (ten_expense _ hw hc).trans
    unfold price
    linarith
  have h : ∑ i, hit v i = 5 := by
    have h := hit_total v
    rw [hw,hc] at h
    norm_num at h
    linarith
  refine (sum_le_sum (fun i _ => sum_le_sum fun j _ => eight_entry v hw hc hu i j)).trans ?_
  simp only [sum_add_distrib,← sum_mul,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,h]
  unfold price
  apply le_of_eq
  ring

theorem charge_bound (hn : N = 6*t+2) (hm : N/2 = 3*t+1) (hf : Grid.Alone 3 (2*t+1)) :
    let R := atCharge (Checks.oddList N) 2
    expense (response R) ≤ R.card * price ↑(N/2:ℕ) := by
  let R := atCharge (Checks.oddList N) 2
  apply (triangle R).trans
  simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum (s:=R)
    (fun v hv => signal_bound _ (candidates hn hm hf hv).1 (mem_atCharge.mp hv).2.2))

end A60.Triples
end
