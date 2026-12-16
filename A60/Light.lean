import A60.Heavy

/-! Exact signed sum of the weight-five terms, including the effects on
    singles, doubles, and on distinct pairs within and between blocks. -/

noncomputable section
namespace A60.Pentads
open Words Words.Table Finset EvenCase Multiplier Bands Triples
variable {m N t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

theorem full_111 (n s : ℚ) : evenValue n s (M [1,1,1]) = 6336*n^2*s-10080*n*s+336*s^5-10080*s^3+70560*s := by
  rw [evenValue,w8_111,
    w6_111,
    w4_111,
    cutoff n s 2 (M [1,1,1]) (by decide +kernel),
    cutoff n s 0 (M [1,1,1]) (by decide +kernel)]
  ring

theorem full_1111 (n s : ℚ) : evenValue n s (M [1,1,1,1]) = 6336*n^2-10080*n+1680*s^4-40320*s^2+114240 := by
  rw [evenValue,w8_1111,
    w6_1111,
    w4_1111,
    cutoff n s 2 (M [1,1,1,1]) (by decide +kernel),
    cutoff n s 0 (M [1,1,1,1]) (by decide +kernel)]
  ring

theorem full_1112 (n s : ℚ) : evenValue n s (M [1,1,1,2]) = 3360*s^3-43680*s := by
  rw [evenValue,w8_1112,
    w6_1112,
    cutoff n s 4 (M [1,1,1,2]) (by decide +kernel),
    cutoff n s 2 (M [1,1,1,2]) (by decide +kernel),
    cutoff n s 0 (M [1,1,1,2]) (by decide +kernel)]
  ring

theorem full_11112 (n s : ℚ) : evenValue n s (M [1,1,1,1,2]) = 10080*s^2-53760 := by
  rw [evenValue,w8_11112,
    w6_11112,
    cutoff n s 4 (M [1,1,1,1,2]) (by decide +kernel),
    cutoff n s 2 (M [1,1,1,1,2]) (by decide +kernel),
    cutoff n s 0 (M [1,1,1,1,2]) (by decide +kernel)]
  ring

theorem full_11113 (n s : ℚ) : evenValue n s (M [1,1,1,1,3]) = 6720*s := by
  rw [evenValue,w8_11113,
    cutoff n s 6 (M [1,1,1,1,3]) (by decide +kernel),
    cutoff n s 4 (M [1,1,1,1,3]) (by decide +kernel),
    cutoff n s 2 (M [1,1,1,1,3]) (by decide +kernel),
    cutoff n s 0 (M [1,1,1,1,3]) (by decide +kernel)]
  ring

theorem full_11122 (n s : ℚ) : evenValue n s (M [1,1,1,2,2]) = 10080*s := by
  rw [evenValue,w8_11122,
    cutoff n s 6 (M [1,1,1,2,2]) (by decide +kernel),
    cutoff n s 4 (M [1,1,1,2,2]) (by decide +kernel),
    cutoff n s 2 (M [1,1,1,2,2]) (by decide +kernel),
    cutoff n s 0 (M [1,1,1,2,2]) (by decide +kernel)]
  ring

def five : Shape := M [1,1,1,1,1]
def hitCost (n s : ℚ) := evenValue n s (M [1,1,1,1]) + evenValue n s (M [1,1,1,1,2])
def freeCost (n s : ℚ) := 2*evenValue n s (M [1,1,1,1,1,1])
def doubleCost (n s : ℚ) := evenValue n s five + evenValue n s (M [1,1,1,1,3])
def outside (n s : ℚ) := 2*evenValue n s (M [1,1,1,1,1,1,1])
def half (n s : ℚ) := evenValue n s five + evenValue n s (M [1,1,1,1,1,2])
def both (n s : ℚ) := evenValue n s (M [1,1,1]) + evenValue n s (M [1,1,1,2,2])
def opposite (n s : ℚ) := 2*evenValue n s (M [1,1,1,2])

def singles (n s : ℚ) (x : ℤ) :=
  evenValue n s (oneShift five x) + evenValue n s (oneShift five (-x))
def doublesF (n s : ℚ) (x : ℤ) :=
  evenValue n s (dblShift five x) + evenValue n s (dblShift five (-x))
def pairsF (n s : ℚ) (x y : ℤ) :=
  evenValue n s (pairShift five x y) + evenValue n s (pairShift five (-x) (-y))

end A60.Pentads
end

noncomputable section
namespace A60.Pentads
open Words Words.Table Finset EvenCase Multiplier Bands Triples
variable {m N t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

theorem sh0 : oneShift (M [1,1,1,1,1]) (0) = M [1,1,1,1,1,1] := by decide +kernel
theorem sh1 : oneShift (M [1,1,1,1,1]) (1) = M [1,1,1,1] := by decide +kernel
theorem sh2 : oneShift (M [1,1,1,1,1]) (-1) = M [1,1,1,1,2] := by decide +kernel
theorem sh3 : dblShift (M [1,1,1,1,1]) (0) = M [1,1,1,1,1,2] := by decide +kernel
theorem sh4 : dblShift (M [1,1,1,1,1]) (1) = M [1,1,1,1,1] := by decide +kernel
theorem sh5 : dblShift (M [1,1,1,1,1]) (-1) = M [1,1,1,1,3] := by decide +kernel
theorem sh6 : pairShift (M [1,1,1,1,1]) (0) (0) = M [1,1,1,1,1,1,1] := by decide +kernel
theorem sh7 : pairShift (M [1,1,1,1,1]) (0) (1) = M [1,1,1,1,1] := by decide +kernel
theorem sh8 : pairShift (M [1,1,1,1,1]) (0) (-1) = M [1,1,1,1,1,2] := by decide +kernel
theorem sh9 : pairShift (M [1,1,1,1,1]) (1) (0) = M [1,1,1,1,1] := by decide +kernel
theorem sh10 : pairShift (M [1,1,1,1,1]) (1) (1) = M [1,1,1] := by decide +kernel
theorem sh11 : pairShift (M [1,1,1,1,1]) (1) (-1) = M [1,1,1,2] := by decide +kernel
theorem sh12 : pairShift (M [1,1,1,1,1]) (-1) (0) = M [1,1,1,1,1,2] := by decide +kernel
theorem sh13 : pairShift (M [1,1,1,1,1]) (-1) (1) = M [1,1,1,2] := by decide +kernel
theorem sh14 : pairShift (M [1,1,1,1,1]) (-1) (-1) = M [1,1,1,2,2] := by decide +kernel

theorem singles_eq (n s : ℚ) {x : ℤ} (hx : x.natAbs ≤ 1) :
    singles n s x = if x = 0 then freeCost n s else hitCost n s := by
  rcases (show x = 0 ∨ x = 1 ∨ x = -1 by omega) with rfl|rfl|rfl <;>
    norm_num [singles,freeCost,hitCost,five,sh0,sh1,sh2] <;> ring

def doubleFree (n s : ℚ) := 2*evenValue n s (M [1,1,1,1,1,2])

theorem doubles_eq (n s : ℚ) {x : ℤ} (hx : x.natAbs ≤ 1) :
    doublesF n s x = if x = 0 then doubleFree n s else doubleCost n s := by
  rcases (show x = 0 ∨ x = 1 ∨ x = -1 by omega) with rfl|rfl|rfl <;>
    norm_num [doublesF,doubleFree,doubleCost,five,sh3,sh4,sh5] <;> ring

theorem pairs_eq (n s : ℚ) {x y : ℤ} (hx : x.natAbs ≤ 1) (hy : y.natAbs ≤ 1) :
    pairsF n s x y = if x = 0 then (if y = 0 then outside n s else half n s)
      else if y = 0 then half n s else if x = y then both n s else opposite n s := by
  rcases (show x = 0 ∨ x = 1 ∨ x = -1 by omega) with rfl|rfl|rfl <;>
    rcases (show y = 0 ∨ y = 1 ∨ y = -1 by omega) with rfl|rfl|rfl <;>
    norm_num [pairsF,outside,half,both,opposite,five,sh6,sh7,sh8,sh9,sh10,sh11,sh12,
      sh13,sh14] <;> ring

def net (w : Fin m → Tone N S) (s : ℚ) (v : V (Fin m)) :=
  ∑ r ∈ light w, response s r v

def loss (w : Fin m → Tone N S) (s : ℚ) (v : V (Fin m)) := |net w s v|

theorem net_symm (w : Fin m → Tone N S) (s : ℚ) (v : V (Fin m)) :
    net w s (-v) = net w s v := by
  have h : (light w).image Neg.neg = light w := by
    ext u
    simp [neg_eq_iff_eq_neg,light]
  conv_rhs =>
    unfold net
    rw [← h,sum_image neg_injective.injOn]
  simp only [net,response_flip]

theorem Family.five_shape (e : Family w t) (i : Fin t) : shape (e.basis i) = five := by
  rw [unit_shape (e.block_info i).2,e.wt]
  decide +kernel

end A60.Pentads
end

noncomputable section
namespace A60.Pentads
open Words Words.Table Finset EvenCase Multiplier Bands Triples
variable {m N t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

namespace Family
variable (e : Family w t)

theorem slot {i : Fin t} {a : Fin m} (ha : a ∈ e.block i) (j : Fin t) :
    e.basis j a = 0 ↔ j ≠ i := by
  constructor
  · rintro he rfl
    exact (mem_active.mp ha) he
  · intro hj
    have hn : a ∉ e.block j := fun h => Finset.disjoint_left.mp
      (e.disjoint (mem_univ j) (mem_univ i) hj) h ha
    simpa [block] using hn

theorem free {a : Fin m} (ha : a ∉ e.full) (i : Fin t) : e.basis i a = 0 := by
  by_contra h
  exact ha (mem_biUnion.mpr ⟨i,mem_univ _,mem_active.mpr h⟩)

theorem net_axis (s : ℚ) (a : Fin m) :
    net w s (unit a) =
      ∑ i, (if e.basis i a = 0 then freeCost m s else hitCost m s) ∧
    net w s (unit a+unit a) =
      ∑ i, (if e.basis i a = 0 then doubleFree m s else doubleCost m s) := by
  constructor
  · rw [net,e.light_sum]
    apply sum_congr rfl
    intro i _
    rw [response,response,shape_single,shape_single,shape_neg,e.five_shape,Pi.neg_apply]
    exact singles_eq _ _ ((e.block_info i).2 a)
  · rw [net,e.light_sum]
    apply sum_congr rfl
    intro i _
    rw [response,response,shape_dbl,shape_dbl,shape_neg,e.five_shape,Pi.neg_apply]
    exact doubles_eq _ _ ((e.block_info i).2 a)

def oneLine (n s : ℚ) (x y : ℤ) :=
  if x = 0 then (if y = 0 then outside n s else half n s)
  else if y = 0 then half n s else if x = y then both n s else opposite n s

theorem net_pair (s : ℚ) {a b : Fin m} (hab : a ≠ b) :
    net w s (unit a-unit b) = (∑ i, oneLine m s (e.basis i a) (-e.basis i b)) ∧
    net w s (unit a+unit b) = ∑ i, oneLine m s (e.basis i a) (e.basis i b) := by
  constructor
  · rw [net,e.light_sum]
    apply sum_congr rfl
    intro i _
    rw [response,response,shape_sub _ hab,shape_sub _ hab,shape_neg,e.five_shape,Pi.neg_apply,Pi.neg_apply]
    have hu := (e.block_info i).2
    exact pairs_eq _ _ (hu a) (y := -e.basis i b) (by simpa using hu b)
  · rw [net,e.light_sum]
    apply sum_congr rfl
    intro i _
    rw [response,response,shape_add _ hab,shape_add _ hab,shape_neg,e.five_shape,Pi.neg_apply,Pi.neg_apply]
    exact pairs_eq _ _ ((e.block_info i).2 a) ((e.block_info i).2 b)

theorem special {f : Fin t → ℚ} (i : Fin t) (b : ℚ)
    (h : ∀ j, j ≠ i → f j = b) : (∑ j, f j) = ((t:ℚ)-1)*b + f i := by
  rw [← sum_erase_add _ _ (mem_univ i),sum_congr rfl (g := fun _ => b)
    (fun j hj => h j (mem_erase.mp hj).1), sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),
    card_univ,Fintype.card_fin,Nat.cast_sub (by have := i.isLt;omega : 1 ≤ t),Nat.cast_one]

theorem two_special {f : Fin t → ℚ} (i j : Fin t) (hij : i ≠ j) (a b : ℚ)
    (h : ∀ k, k ≠ i → k ≠ j → f k = b) (hi : f i = a) (hj : f j = a) :
    (∑ k, f k) = ((t:ℚ)-2)*b+2*a := by
  have he (k) : f k = b + (if k = i then a-b else 0) + (if k = j then a-b else 0) := by
    by_cases hk : k = i
    · subst k;simp [hi,hij]
    by_cases hk' : k = j
    · subst k;simp [hj,hk]
    simp [hk,hk',h k hk hk']
  simp only [he,sum_add_distrib,sum_ite_eq',mem_univ,if_true,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

end Family

end A60.Pentads
end

noncomputable section
namespace A60.Pentads
open Words Words.Table Finset EvenCase Multiplier Bands Triples
variable {m N t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

def loopFree (n t s : ℚ) := 2*(|t*doubleFree n s| + |t*freeCost n s|)
def loopFull (n t s : ℚ) :=
  2*(|(t-1)*doubleFree n s + doubleCost n s| + |(t-1)*freeCost n s + hitCost n s|)
def freePair (n t s : ℚ) := 2*|t*outside n s|
def halfPair (n t s : ℚ) := 2*|(t-1)*outside n s+half n s|
def acrossPair (n t s : ℚ) := 2*|(t-2)*outside n s+2*half n s|
def withinPair (n t s : ℚ) :=
  |(t-1)*outside n s+opposite n s| + |(t-1)*outside n s+both n s|

namespace Family
variable (e : Family w t)
variable {a b : Fin m} {i j : Fin t}

theorem loop_free (s : ℚ) (ha : a ∉ e.full) :
    loops (loss w s) a = loopFree m t s := by
  obtain ⟨h1,h2⟩ := e.net_axis s a
  simp only [loops,loss,h1,h2,e.free ha,if_true,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,loopFree]

theorem loop_full (s : ℚ) (ha : a ∈ e.block i) :
    loops (loss w s) a = loopFull m t s := by
  obtain ⟨h1,h2⟩ := e.net_axis s a
  simp only [loops,loss,h1,h2,e.slot ha]
  rw [special i (doubleFree m s) (by intro j hj; exact if_pos hj),
    special i (freeCost m s) (by intro j hj; exact if_pos hj)]
  simp [loopFull]

theorem two_free (s : ℚ) (ha : a ∉ e.full) (hb : b ∉ e.full) (hab : a ≠ b) :
    twoTests (loss w s) a b = freePair m t s := by
  obtain ⟨h1,h2⟩ := e.net_pair s hab
  simp only [twoTests,loss,h1,h2,oneLine,e.free ha,e.free hb,neg_zero,if_true,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,freePair,two_mul]

theorem one_free (s : ℚ) (ha : a ∈ e.block i) (hb : b ∉ e.full) (hab : a ≠ b) :
    twoTests (loss w s) a b = halfPair m t s := by
  obtain ⟨h1,h2⟩ := e.net_pair s hab
  simp only [twoTests,loss,h1,h2,oneLine,e.slot ha,e.free hb,neg_zero,if_true]
  rw [special i (outside m s) (by intro j hj;exact if_pos hj)]
  simp [halfPair,two_mul]

theorem two_symm (s : ℚ) (a b : Fin m) :
    twoTests (loss w s) a b = twoTests (loss w s) b a := by
  rw [twoTests,twoTests,add_comm (unit a) (unit b),show unit a-unit b = -(unit b-unit a) by abel]
  simp only [loss,net_symm]

theorem two_full (s : ℚ) (ha : a ∈ e.block i) (hb : b ∈ e.block j)
    (hab : a ≠ b) (hij : i ≠ j) :
    twoTests (loss w s) a b = acrossPair m t s := by
  obtain ⟨h1,h2⟩ := e.net_pair s hab
  have hh (g : Fin t → ℤ) (hg : ∀ k, g k = 0 ↔ k ≠ j) :
      (∑ k, oneLine m s (e.basis k a) (g k)) = ((t:ℚ)-2)*outside m s + 2*half m s := by
    apply two_special i j hij
    · intro k hk hk';simp [oneLine,e.slot ha,hg,hk,hk']
    · simp [oneLine,e.slot ha,hg,hij]
    · simp [oneLine,e.slot ha,hg,Ne.symm hij]
  rw [twoTests,loss,loss,h1,h2,hh (fun k => -e.basis k b) (by simp [e.slot hb]),
    hh (fun k => e.basis k b) (e.slot hb),acrossPair,← two_mul]

theorem paired_within (s : ℚ) (ha : a ∈ e.block i) (hb : b ∈ e.block i) (hab : a ≠ b) :
    twoTests (loss w s) a b = withinPair m t s := by
  obtain ⟨h1,h2⟩ := e.net_pair s hab
  rw [twoTests,loss,loss,h1,h2,special i (outside m s)
    (by intro j hj;simp [oneLine,e.slot ha,e.slot hb,hj]),
    special i (outside m s) (by intro j hj;simp [oneLine,e.slot ha,e.slot hb,hj])]
  have hu := e.abs_entry i ha
  have hv := e.abs_entry i hb
  simp only [oneLine,e.slot ha,e.slot hb,neg_eq_zero,ne_eq,not_true_eq_false,if_false,withinPair]
  split_ifs <;> first | omega | rfl | exact add_comm _ _

end Family

end A60.Pentads
end

noncomputable section
namespace A60.Pentads
open Words Words.Table Finset EvenCase Multiplier Bands Triples
variable {m N t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

def freeRow (n t s : ℚ) :=
  5*t*halfPair n t s + (n-5*t-1)*freePair n t s
def fullRow (n t s : ℚ) :=
  4*withinPair n t s + (5*t-5)*acrossPair n t s + (n-5*t)*halfPair n t s
def lightCost (n t s : ℚ) :=
  5*t*(fullRow n t s+loopFull n t s) + (n-5*t)*(freeRow n t s+loopFree n t s)

theorem sum_piece (R : Finset (Fin m)) (a b : ℚ) :
    (∑ i, if i ∈ R then a else b) = R.card*a + ((m:ℚ)-R.card)*b := by
  have he (i : Fin m) : (if i ∈ R then a else b) = (if i ∈ R then a-b else 0) + b := by
    split <;> simp
  simp only [he,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem sum_off {F G : Fin m → ℚ} (a : Fin m) (h : ∀ b, a ≠ b → F b = G b) :
    (∑ b ∈ univ.erase a, F b) = (∑ b, G b) - G a := by
  rw [← sum_erase_add univ G (mem_univ a),add_sub_cancel_right]
  exact sum_congr rfl fun b hb => h b (mem_erase.mp hb).1.symm

namespace Family
variable (e : Family w t) {a : Fin m} {i : Fin t}

theorem free_row (s : ℚ) (ha : a ∉ e.full) :
    (∑ b ∈ univ.erase a, twoTests (loss w s) a b) = freeRow m t s := by
  let P (b) := if b ∈ e.full then halfPair m t s else freePair m t s
  have hh (b) (hab : a ≠ b) : twoTests (loss w s) a b = P b := by
    unfold P
    split
    · rename_i hb
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hb
      rw [two_symm]
      exact e.one_free s hj ha hab.symm
    · exact e.two_free s ha (by assumption) hab
  rw [sum_off a hh]
  unfold P
  rw [sum_piece,if_neg ha,e.card_full,freeRow]
  push_cast
  ring

theorem full_row (s : ℚ) (ha : a ∈ e.block i) :
    (∑ b ∈ univ.erase a, twoTests (loss w s) a b) = fullRow m t s := by
  let P (b) := (if b ∈ e.full then acrossPair m t s else halfPair m t s) +
    (if b ∈ e.block i then withinPair m t s - acrossPair m t s else 0)
  have hsub : e.block i ⊆ e.full := fun _ h => mem_biUnion.mpr ⟨i,mem_univ _,h⟩
  have hh (b) (hab : a ≠ b) : twoTests (loss w s) a b = P b := by
    unfold P
    by_cases hb : b ∈ e.block i
    · rw [if_pos (hsub hb),if_pos hb,e.paired_within s ha hb hab]
      ring
    rw [if_neg hb,add_zero]
    split
    · rename_i hf
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hf
      exact e.two_full s ha hj hab (by rintro rfl; contradiction)
    · exact e.one_free s ha (by assumption) hab
  rw [sum_off a hh]
  unfold P
  rw [sum_add_distrib,sum_piece,sum_piece,if_pos ha,if_pos (hsub ha),
    (e.block_info i).1,e.card_full,fullRow]
  push_cast
  ring

include e in
theorem exact_light (s : ℚ) :
    budget (loss w s) = lightCost m t s := by
  rw [split_budget _ (by intro v; simp [loss,net_symm]),ordered,off,← sum_add_distrib]
  trans ∑ a, if a ∈ e.full then fullRow m t s+loopFull m t s else freeRow m t s+loopFree m t s
  · apply sum_congr rfl
    intro a _
    split
    · rename_i ha
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
      rw [e.full_row s hi,e.loop_full s hi]
    · rename_i ha
      rw [e.free_row s ha,e.loop_free s ha]
  · rw [sum_piece,e.card_full,lightCost]
    push_cast
    ring

end Family

end A60.Pentads
end

noncomputable section
namespace A60.Pentads
open Words Words.Table Finset EvenCase Multiplier Bands Triples
variable {m N t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

namespace Family
variable (e : Family w t)

include e

theorem split_residue (s : ℚ) (v : V (Fin m)) :
    residue w s v = net w s v + ∑ r ∈ heavy w, response s r v := by
  have hh : heavy w = (short w).filter (fun r => ¬weight r = 5) := by
    ext r
    rw [heavy,mem_filter,mem_filter]
    by_cases h : r ∈ short w
    · obtain ⟨hw,hz,hn⟩ := mem_short.mp h
      have := e.joint.weight_dvd hw hz
      have := mt weight_eq_zero.mp hn
      simp only [h,true_and]
      omega
    simp [h]
  rw [net,light,hh,sum_filter_add_sum_filter_not]
  rfl

theorem exact_mass (s : ℚ) : residue w s 0 = t*(2*evenValue m s five) := by
  have hz : (∑ r ∈ heavy w, response s r 0) = 0 := by
    apply sum_eq_zero
    intro r hr
    rw [response,zero_sub,shape_neg]
    apply beyond
    rw [shape_sum,(mem_filter.mp hr).2]
    decide
  rw [split_residue e,hz,add_zero,net,e.light_sum]
  simp only [response,zero_sub,shape_neg,e.five_shape,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,two_mul]

theorem cost_bound (s : ℚ) : cost w s ≤ lightCost m t s + heavy_cost t := by
  rw [← e.exact_light]
  refine le_trans ?_ (add_le_add le_rfl (e.heavy_bound s))
  unfold cost budget
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [e.split_residue,← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by decide)

theorem enough (s g : ℚ)
    (hp : massF m s g + t*(2*evenValue m s five) +
      (2*m*|err m s| + (lightCost m t s + heavy_cost t)) < N*scaleD m s) :
    Enough w s g := by
  unfold Enough
  rw [e.exact_mass]
  exact lt_of_le_of_lt (add_le_add le_rfl (add_le_add le_rfl (e.cost_bound s))) hp

end Family

end A60.Pentads
end
