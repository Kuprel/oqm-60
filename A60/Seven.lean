import A60.Joint

/-! The seven-line estimate, using incidence at each queried coordinate. -/

noncomputable section
namespace A60.Bands
open Words Words.Table Finset EvenCase Multiplier
variable {m N : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

theorem correction_far (v r : V (Fin m)) (hv : weight v ≤ 2)
    (hr : 7 ≤ weight r) (g A : ℚ) : correction g A delta (v-r) = 0 := by
  have he : correction g A delta (v-r) = correction g A (0 : F (Fin m)) (v-r) := by
    apply correction_local
    intro z hz _
    have hn : v-r+z ≠ 0 := by
      intro h
      have hvr : r = v+z := by rw [sub_add_eq_add_sub] at h; exact (sub_eq_zero.mp h).symm
      rw [hvr] at hr
      have := weight_add v z
      omega
    exact if_neg hn
  rw [he,map_zero]
  rfl

theorem correction_five (v r : V (Fin m)) (hv : weight v ≤ 2)
    (hr : weight r = 5) (hu : ∀ i, (r i).natAbs ≤ 1) (g A : ℚ) :
    correction g A delta (v-r) = 0 := by
  apply correction_zero
  by_contra! hn
  unfold unpaired at hn
  push Not at hn
  have he : weight r ≤ weight v := by
    apply sum_le_sum
    intro i _
    have := hn i
    have := hu i
    simp only [Pi.sub_apply] at *
    omega
  omega

def Regular (w : Fin m → Tone N S) := ∀ r ∈ short w,
  7 ≤ weight r ∨ (weight r = 5 ∧ ∀ i, (r i).natAbs ≤ 1)

theorem Joint.regular {p : ℕ} (h : Joint p w) (hp : p = 5 ∨ p = 7) : Regular w := by
  intro r hr
  obtain ⟨hw,hz,hv⟩ := mem_short.mp hr
  have := h.weight_dvd hw hz
  have := mt weight_eq_zero.mp hv
  by_cases h7 : 7 ≤ weight r
  · exact Or.inl h7
  have he : weight r = p ∧ weight r = 5 := by rcases hp with rfl|rfl <;> omega
  exact Or.inr ⟨he.2,(h.units hw hz he.1 hv).2⟩

def residue (w : Fin m → Tone N S) (s : ℚ) (v : V (Fin m)) : ℚ :=
  ∑ r ∈ short w, evenValue m s (shape (v-r))

theorem Regular.coeff (h : Regular w) (s g : ℚ) (a : Tone N S) (v : V (Fin m))
    (ha : a.freq = freq w v) (hv : weight v ≤ 2) :
    (evenSeed w s g (adjust m s)).asRecipe.coeff a.packet =
      base s g v + residue w s v := by
  have hz : 0 ∉ short w := by simp
  rw [(short_covers w).even _ _ _ a v ha hv,sum_insert hz,sub_zero]
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro r hr
  have hc (A : ℚ) : correction g A delta (v-r) = 0 := by
    rcases h r hr with h|⟨h,hu⟩
    · exact correction_far _ _ hv h _ _
    · exact correction_five _ _ hv h hu _ _
  rw [LinearMap.add_apply,Pi.add_apply,hc,add_zero,even_value,Fintype.card_fin]

theorem unit_shape {r : V (Fin m)} (hu : ∀ i, (r i).natAbs ≤ 1) :
    shape r = weight r • ({1}:Shape) := by
  rw [shape,weight,sum_smul]
  apply sum_congr rfl
  intro i _
  have hi := hu i
  rcases (show (r i).natAbs = 0 ∨ (r i).natAbs = 1 by omega) with h|h <;>
    rw [h] <;> decide +kernel

end A60.Bands
end

noncomputable section
namespace A60.Bands
open Words Words.Table Finset EvenCase Multiplier
variable {m N : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

theorem beyond (n s : ℚ) (L : Shape) (h : 8 < L.sum) : evenValue n s L = 0 := by
  rw [evenValue,cutoff _ _ _ _ h,cutoff n s 6 L (by omega),cutoff n s 4 L (by omega),
    cutoff n s 2 L (by omega),cutoff n s 0 L (by omega)]
  ring

theorem full_11111 (n s : ℚ) : evenValue n s (M [1,1,1,1,1]) = 6720*s^3-100800*s := by
  rw [evenValue,w8_11111,
    w6_11111,
    cutoff n s 4 (M [1,1,1,1,1]) (by decide +kernel),
    cutoff n s 2 (M [1,1,1,1,1]) (by decide +kernel),
    cutoff n s 0 (M [1,1,1,1,1]) (by decide +kernel)]
  ring

theorem full_111111 (n s : ℚ) : evenValue n s (M [1,1,1,1,1,1]) = 20160*s^2-120960 := by
  rw [evenValue,w8_111111,
    w6_111111,
    cutoff n s 4 (M [1,1,1,1,1,1]) (by decide +kernel),
    cutoff n s 2 (M [1,1,1,1,1,1]) (by decide +kernel),
    cutoff n s 0 (M [1,1,1,1,1,1]) (by decide +kernel)]
  ring

theorem full_111112 (n s : ℚ) : evenValue n s (M [1,1,1,1,1,2]) = 20160*s := by
  rw [evenValue,w8_111112,
    cutoff n s 6 (M [1,1,1,1,1,2]) (by decide +kernel),
    cutoff n s 4 (M [1,1,1,1,1,2]) (by decide +kernel),
    cutoff n s 2 (M [1,1,1,1,1,2]) (by decide +kernel),
    cutoff n s 0 (M [1,1,1,1,1,2]) (by decide +kernel)]
  ring

theorem full_1111111 (n s : ℚ) : evenValue n s (M [1,1,1,1,1,1,1]) = 40320*s := by
  rw [evenValue,w8_1111111,
    cutoff n s 6 (M [1,1,1,1,1,1,1]) (by decide +kernel),
    cutoff n s 4 (M [1,1,1,1,1,1,1]) (by decide +kernel),
    cutoff n s 2 (M [1,1,1,1,1,1,1]) (by decide +kernel),
    cutoff n s 0 (M [1,1,1,1,1,1,1]) (by decide +kernel)]
  ring

theorem full_1111112 (n s : ℚ) : evenValue n s (M [1,1,1,1,1,1,2]) = 20160 := by
  rw [evenValue,w8_1111112,
    cutoff n s 6 (M [1,1,1,1,1,1,2]) (by decide +kernel),
    cutoff n s 4 (M [1,1,1,1,1,1,2]) (by decide +kernel),
    cutoff n s 2 (M [1,1,1,1,1,1,2]) (by decide +kernel),
    cutoff n s 0 (M [1,1,1,1,1,1,2]) (by decide +kernel)]
  ring

theorem full_11111111 (n s : ℚ) : evenValue n s (M [1,1,1,1,1,1,1,1]) = 40320 := by
  rw [evenValue,w8_11111111,
    cutoff n s 6 (M [1,1,1,1,1,1,1,1]) (by decide +kernel),
    cutoff n s 4 (M [1,1,1,1,1,1,1,1]) (by decide +kernel),
    cutoff n s 2 (M [1,1,1,1,1,1,1,1]) (by decide +kernel),
    cutoff n s 0 (M [1,1,1,1,1,1,1,1]) (by decide +kernel)]
  ring

def sev : Shape := M [1,1,1,1,1,1,1]

def oneShift (L : Shape) (x : ℤ) : Shape :=
  atom (x-1).natAbs + L.erase x.natAbs

def pairShift (L : Shape) (x y : ℤ) : Shape :=
  atom (y-1).natAbs + (oneShift L x).erase y.natAbs

def dblShift (L : Shape) (x : ℤ) : Shape :=
  atom (x-2).natAbs + L.erase x.natAbs

theorem shape_single (v : V (Fin m)) (a : Fin m) :
    shape (unit a-v) = oneShift (shape v) (v a) := by
  rw [← shape_neg,neg_sub,shape_minus]
  rfl

theorem shape_sub (v : V (Fin m)) {a b : Fin m} (h : a ≠ b) :
    shape (unit a-unit b-v) = pairShift (shape v) (v a) (-v b) := by
  rw [← shape_neg,show -(unit a-unit b-v) = v-unit a+unit b by abel,shape_plus,shape_minus,
    Pi.sub_apply,show unit a b = 0 from if_neg h.symm,sub_zero,pairShift,oneShift,
    show -v b-1 = -(v b+1) by abel,Int.natAbs_neg,Int.natAbs_neg]

theorem shape_add (v : V (Fin m)) {a b : Fin m} (h : a ≠ b) :
    shape (unit a+unit b-v) = pairShift (shape v) (v a) (v b) := by
  rw [← shape_neg,neg_sub,← sub_sub,shape_minus,shape_minus,Pi.sub_apply,
    show unit a b = 0 from if_neg h.symm,sub_zero]
  rfl

theorem shape_dbl (v : V (Fin m)) (a : Fin m) :
    shape (unit a+unit a-v) = dblShift (shape v) (v a) := by
  rw [← shape_neg,neg_sub,shape_replace v _ a (by intro b hb;simp [unit,hb])]
  simp [unit,dblShift]

end A60.Bands
end

noncomputable section
namespace A60.Bands
open Words Words.Table Finset EvenCase Multiplier
variable {m N : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

theorem one_limit (n s : ℚ) (hs : s = 0 ∨ s = 1) (x : ℤ) (hx : x.natAbs ≤ 1) :
    |evenValue n s (oneShift sev x)| ≤ 120960 := by
  rcases (show x = -1 ∨ x = 0 ∨ x = 1 by omega) with rfl|rfl|rfl
  · rw [show (oneShift sev (-1)) = M [1,1,1,1,1,1,2] by decide +kernel,full_1111112]
    rcases hs with rfl|rfl <;> norm_num
  · rw [show (oneShift sev (0)) = M [1,1,1,1,1,1,1,1] by decide +kernel,full_11111111]
    rcases hs with rfl|rfl <;> norm_num
  · rw [show (oneShift sev (1)) = M [1,1,1,1,1,1] by decide +kernel,full_111111]
    rcases hs with rfl|rfl <;> norm_num

theorem pair_limit (n s : ℚ) (hs : s = 0 ∨ s = 1) (x y : ℤ) (hx : x.natAbs ≤ 1)
    (hy : y.natAbs ≤ 1) :
    |evenValue n s (pairShift sev x y)| ≤ 47040*s*((x.natAbs:ℚ)+y.natAbs) := by
  rcases (show x = -1 ∨ x = 0 ∨ x = 1 by omega) with rfl|rfl|rfl <;>
    rcases (show y = -1 ∨ y = 0 ∨ y = 1 by omega) with rfl|rfl|rfl
  · rw [beyond _ _ (pairShift sev (-1) (-1)) (by decide +kernel)]
    rcases hs with rfl|rfl <;> norm_num
  · rw [beyond _ _ (pairShift sev (-1) (0)) (by decide +kernel)]
    rcases hs with rfl|rfl <;> norm_num
  · rw [show (pairShift sev (-1) (1)) = M [1,1,1,1,1,2] by decide +kernel,full_111112]
    rcases hs with rfl|rfl <;> norm_num
  · rw [beyond _ _ (pairShift sev (0) (-1)) (by decide +kernel)]
    rcases hs with rfl|rfl <;> norm_num
  · rw [beyond _ _ (pairShift sev (0) (0)) (by decide +kernel)]
    rcases hs with rfl|rfl <;> norm_num
  · rw [show (pairShift sev (0) (1)) = M [1,1,1,1,1,1,1] by decide +kernel,full_1111111]
    rcases hs with rfl|rfl <;> norm_num
  · rw [show (pairShift sev (1) (-1)) = M [1,1,1,1,1,2] by decide +kernel,full_111112]
    rcases hs with rfl|rfl <;> norm_num
  · rw [show (pairShift sev (1) (0)) = M [1,1,1,1,1,1,1] by decide +kernel,full_1111111]
    rcases hs with rfl|rfl <;> norm_num
  · rw [show (pairShift sev (1) (1)) = M [1,1,1,1,1] by decide +kernel,full_11111]
    rcases hs with rfl|rfl <;> norm_num

theorem dbl_limit (n s : ℚ) (hs : s = 0 ∨ s = 1) (x : ℤ) (hx : x.natAbs ≤ 1) :
    |evenValue n s (dblShift sev x)| ≤ 47040*s*((x.natAbs:ℚ)+x.natAbs) := by
  rcases (show x = -1 ∨ x = 0 ∨ x = 1 by omega) with rfl|rfl|rfl
  · rw [beyond _ _ (dblShift sev (-1)) (by decide +kernel)]
    rcases hs with rfl|rfl <;> norm_num
  · rw [beyond _ _ (dblShift sev (0)) (by decide +kernel)]
    rcases hs with rfl|rfl <;> norm_num
  · rw [show (dblShift sev (1)) = M [1,1,1,1,1,1,1] by decide +kernel,full_1111111]
    rcases hs with rfl|rfl <;> norm_num

end A60.Bands
end

noncomputable section
namespace A60.Bands
open Words Words.Table Finset EvenCase Multiplier
variable {m N : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

theorem Joint.shape7 (h : Joint 7 w) (v) (hv : v ∈ short w) :
    shape v = sev ∧ ∀ i, (v i).natAbs ≤ 1 := by
  obtain ⟨hw,hz,hv'⟩ := mem_short.mp hv
  have he := h.seven v hv
  have hu := (h.units hw hz he hv').2
  refine ⟨?_,hu⟩
  rw [unit_shape hu,he]
  decide +kernel

theorem Joint.incidence (h : Joint 7 w) (i : Fin m) :
    (∑ v ∈ short w, ((v i).natAbs:ℚ)) ≤ 2 := by
  exact_mod_cast h.tally _ (Subset.refl _) h.seven i

theorem Joint.total7 (h : Joint 7 w) : ((short w).card:ℚ) ≤ m*2/7 := by
  rw [le_div_iff₀ (by decide : (0:ℚ)<7)]
  exact_mod_cast h.seven_count

theorem Joint.mass7 (h : Joint 7 w) (s : ℚ) (hs : s = 0 ∨ s = 1) :
    residue w s 0 ≤ 11520*m := by
  unfold residue
  calc
    _ ≤ ∑ _ ∈ short w, (40320:ℚ) := by
      apply sum_le_sum
      intro r hr
      rw [zero_sub,shape_neg,(h.shape7 r hr).1,sev,full_1111111]
      rcases hs with rfl|rfl <;> norm_num
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul];linarith [h.total7]

theorem Joint.single7 (h : Joint 7 w) (s : ℚ) (hs : s = 0 ∨ s = 1) (a : Fin m) :
    |residue w s (unit a)| ≤ 34560*m := by
  unfold residue
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ short w, (120960:ℚ) := by
      apply sum_le_sum
      intro r hr
      obtain ⟨he,hu⟩ := h.shape7 r hr
      rw [shape_single,he]
      exact one_limit _ _ hs _ (hu a)
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul];linarith [h.total7]

theorem Joint.pair7 (h : Joint 7 w) (s : ℚ) (hs : s = 0 ∨ s = 1)
    (a b : Fin m) (v : V (Fin m)) (hv : (v = unit a-unit b ∧ a ≠ b) ∨ v = unit a+unit b) :
    |residue w s v| ≤ 188160*s := by
  unfold residue
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ r ∈ short w, 47040*s*(((r a).natAbs:ℚ)+(r b).natAbs) := by
      apply sum_le_sum
      intro r hr
      obtain ⟨he,hu⟩ := h.shape7 r hr
      rcases hv with ⟨rfl,hab⟩|rfl
      · rw [shape_sub r hab,he]
        simpa only [Int.natAbs_neg] using pair_limit m s hs (r a) (-r b) (hu a) (by simpa using hu b)
      · by_cases hab : a = b
        · subst b
          rw [shape_dbl,he]
          exact dbl_limit _ _ hs _ (hu _)
        · rw [shape_add r hab,he]
          exact pair_limit _ _ hs _ _ (hu _) (hu _)
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib]
      rcases hs with rfl|rfl <;> linarith [h.incidence a,h.incidence b]

end A60.Bands
end

noncomputable section
namespace A60.Bands
open Words Words.Table Finset EvenCase Multiplier
variable {m N : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

def cost (w : Fin m → Tone N S) (s : ℚ) :=
  ∑ i : Test m 1, 2*|residue w s (testVec i)|

def extra7 (n s : ℚ) := (n^2+n)*(2*(188160*s))+n*(2*(34560*n))

theorem Joint.test7 (h : Joint 7 w) (s : ℚ) (hs : s = 0 ∨ s = 1) (i : Test m 1) :
    2*|residue w s (testVec i)| ≤
    2*(188160*s) + if i.2.val = 2*i.1.val+1 then 2*(34560*(m:ℚ)) else 0 := by
  unfold testVec
  split_ifs with h1 h2 h3 <;> try omega
  · rw [add_zero]
    exact mul_le_mul_of_nonneg_left
      (h.pair7 s hs i.1 _ _ (Or.inl ⟨rfl,Fin.ne_of_val_ne (by dsimp;omega)⟩)) (by decide)
  · rw [add_zero]
    exact mul_le_mul_of_nonneg_left (h.pair7 s hs i.1 _ _ (Or.inr rfl)) (by decide)
  · have := h.single7 s hs i.1
    rcases hs with rfl|rfl <;> linarith

theorem sum_last (m : ℕ) (c : ℚ) :
    (∑ i : Test m 1, if i.2.val = 2*i.1.val+1 then c else 0) = m*c := by
  rw [Fintype.sum_sigma]
  have he (i : Fin m) : (∑ j : Fin (2*i.val+1+1), if j.val = 2*i.val+1 then c else 0) = c := by
    rw [sum_eq_single_of_mem (Fin.last (2*i.val+1)) (mem_univ _)]
    · simp
    · intro j _ hj
      exact if_neg (by intro h;exact hj (Fin.ext h))
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem Joint.cost7 (h : Joint 7 w) (s : ℚ) (hs : s = 0 ∨ s = 1) :
    cost w s ≤ extra7 m s := by
  refine (sum_le_sum (s := univ) (fun i _ => h.test7 s hs i)).trans_eq ?_
  rw [sum_add_distrib,sum_last,sum_const,card_univ,count_tests,nsmul_eq_mul]
  simp [extra7]

theorem reserve7 (n s : ℚ) (hs : (s = 0 ∧ 7 ≤ n) ∨ (s = 1 ∧ 13 ≤ n)) :
    massF n s 4 + 11520*n + (2*n*|err n s| + extra7 n s) < (4*n-1)*scaleD n s := by
  rcases hs with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le h
    simp only [massF,adjust,scaleD,err,extra7,e0_nil,e0_11,e0_2,e0_1,zero_mul,add_zero,abs_zero]
    apply sub_pos.mp
    ring_nf
    positivity
  · obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le h
    have he : 0 ≤ err (13+x) 1 := by
      rw [err,scaleD,e1_1,e1_11]
      ring_nf
      positivity
    rw [abs_of_nonneg he]
    simp only [massF,adjust,scaleD,err,extra7,e1_nil,e1_11,e1_2,e1_1]
    apply sub_pos.mp
    ring_nf
    positivity

end A60.Bands
end

noncomputable section
namespace A60.Bands
open Words Words.Table Finset EvenCase Multiplier
variable {m N : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

theorem test_cost {s g : ℚ} (hg : 0 < g) (hn : 0 < N) (r : Recipe N S)
    (he : ∀ i : Test m 1, r.coeff (request w i).packet =
      base s g (testVec i) + residue w s (testVec i)) :
    (∑ i : Test m 1, 2*|r.coeff (request w i).packet - (N:ℚ)*scaleD m s *
      requested (Checks.goal N) (Checks.goal N) (s*Checks.goal N) i|) ≤
      2*m*|err m s| + cost w s := by
  rw [← base_cost (m := m) s g hg hn,cost,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [he,add_sub_right_comm,← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by decide)

def Enough (w : Fin m → Tone N S) (s g : ℚ) :=
  massF m s g + residue w s 0 + (2*m*|err m s| + cost w s) < N*scaleD m s

theorem Regular.checks (h : Regular w) (hf : FreeFour w 1) (hm : 2 ≤ m) (hn : 0 < N)
    (s g : ℚ) (hs : s = 0 ∨ s = 1) (hg : 0 < g) (ht : Enough w s g) :
    RationalChecks (request w : Test m 1 → _)
      (requested (Checks.goal N) (Checks.goal N) (s*Checks.goal N))
      (evenSeed w s g (adjust m s)).asRecipe (N*scaleD m s) := by
  have hp := (margin m s (by exact_mod_cast hm) hs).1
  refine hf.checks (by decide) _ _ _ (mul_pos (by positivity) hp) ?_
  have hz := h.coeff s g (Tone.zero N S) 0 (by simp [Tone.zero]) (by simp)
  simp only [Tone.zero,base_mass] at hz
  have he (i : Test m 1) := h.coeff s g (request w i) _ (freq_test w i).symm (test_size i).1
  have hc := test_cost (w := w) (s := s) hg hn (evenSeed w s g (adjust m s)).asRecipe he
  rw [hz]
  exact lt_of_le_of_lt (add_le_add le_rfl hc) ht

theorem Joint.enough7 (h : Joint 7 w) (hn : 4*m ≤ N+1) (s : ℚ)
    (hs : (s = 0 ∧ 7 ≤ m) ∨ (s = 1 ∧ 13 ≤ m)) : Enough w s 4 := by
  have hs' : s = 0 ∨ s = 1 := hs.imp And.left And.left
  have hm : 2 ≤ m := by rcases hs with h|h <;> omega
  have hp := (margin m s (by exact_mod_cast hm) hs').1
  have he : 4*(m:ℚ)-1 ≤ N := sub_le_iff_le_add.mpr (by exact_mod_cast hn)
  have hr := reserve7 m s (by exact_mod_cast hs)
  exact lt_of_le_of_lt (add_le_add (add_le_add le_rfl (h.mass7 s hs'))
    (add_le_add le_rfl (h.cost7 s hs'))) (hr.trans_le (mul_le_mul_of_nonneg_right he hp.le))

end A60.Bands
end

noncomputable section
namespace A60.Bands
open Words Words.Table Finset EvenCase Multiplier
variable {m N : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

open Checks

theorem joint_group {p b : ℕ} {s g : ℚ} {he : N%2 = 1} {hb : b ≤ 1}
    (h : Joint p (evenList N b he hb)) (hp : p = 5 ∨ p = 7)
    (hm : 2 ≤ count N b) (hs : s = 0 ∨ s = 1)
    (hg : 0 < g) (ht : Enough (evenList N b he hb) s g) : Group N b he hb s := by
  have ha := (margin (count N b) s (by exact_mod_cast hm) hs).2.1
  refine ⟨g,adjust (count N b) s,N*scaleD (count N b) s,hg,ha,?_⟩
  rw [evenWeight,if_neg (by omega)]
  exact (h.regular hp).checks (h.four (by omega)) hm (by omega) s g hs hg ht

theorem small_group {p b : ℕ} {s : ℚ} {he : N%2 = 1} {hb : b ≤ 1}
    (h : Joint p (evenList N b he hb)) (hm : 2 ≤ count N b) (hs : s = 0 ∨ s = 1)
    (ht : count N b < p) : Group N b he hb s := by
  have ha := (margin (count N b) s (by exact_mod_cast hm) hs).2.1
  refine ⟨2,adjust (count N b) s,N*scaleD (count N b) s,by decide,ha,?_⟩
  rw [evenWeight,if_neg (by omega)]
  exact (h.small ht).checks hm (by unfold count;omega) s hs

theorem group_seven {b k : ℕ} (he : N%2 = 1) (hb : b ≤ 1) (hn : N+1 = 2*(7*k))
    (hf : Grid.Apart 7 k) (s : ℚ) (hs : s = 0 ∨ (s = 1 ∧ b = N/2%2)) :
    Group N b he hb s := by
  have h := isolated he hb hn (by decide) (by decide) hf
  have hm : 2 ≤ count N b := by unfold count;omega
  have hs' : s = 0 ∨ s = 1 := hs.imp_right And.left
  by_cases hsmall : count N b < 7
  · exact small_group h hm hs' hsmall
  have hk : k ≠ 3 := by
    rintro rfl
    have := hf 3 (by decide) (by decide);omega
  refine joint_group h (Or.inr rfl) hm hs' (by decide : (0:ℚ) < 4)
    (h.enough7 (by unfold count;omega) _ ?_)
  rcases hs with rfl|⟨rfl,hb'⟩
  · exact Or.inl ⟨rfl,by omega⟩
  · refine Or.inr ⟨rfl,?_⟩
    unfold count at *
    by_cases hh : k = 2
    · omega
    omega

theorem seven_valid {k : ℕ} (hn : N+1 = 2*(7*k)) (hf : Grid.Apart 7 k) : Valid N := by
  have he : N%2 = 1 := by omega
  rw [Valid,dif_pos he]
  exact ⟨group_seven he _ hn hf _ (Or.inl rfl),group_seven he _ hn hf _ (Or.inr ⟨rfl,rfl⟩)⟩

theorem seven_law {k : ℕ} (hn : N+1 = 2*(7*k)) (hf : Grid.Apart 7 k) : SmallLaw N :=
  (uniform_of_valid (seven_valid hn hf)).compress

theorem path97 : SmallLaw 97 := by
  apply seven_law (k := 7) rfl
  intro p hp hd
  exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd))

end A60.Bands
end
