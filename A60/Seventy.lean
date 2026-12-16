import A60.Loss

/-! The two grids at q = 70. The zero entry of each reflected grid is the new origin. -/

noncomputable section
namespace A60.Seventy
open Words Finset Bands Pentads EvenCase Checks Loss
open ThirtyFive (Axes)

def w₀ : Fin 17 → Tone 69 (band 69 1) := evenList 69 1 (by decide) (by decide)
def w₁ : Fin 17 → Tone 69 (band 69 0) := evenList 69 0 (by decide) (by decide)

def cells {m : ℕ} (b : ℕ) (v : V (Fin m)) :=
  Grid.slices 5 7 7 (Grid.twist (skew (35-b) v))

def Rectangle (a : ℕ → ℕ → ℤ) :=
  ∀ i, i < 5 → ∀ j, j < 7 → ∀ x, x < 5 → ∀ y, y < 7 →
    a i j = a i y + a x j - a x y

theorem rectangle (b : ℕ) (hb : b ≤ 1) (v : V (Fin (count 69 b)))
    (hv : freq (evenList 69 b (by decide) hb) v = 0) : Rectangle (cells b v) := by
  let z := zeta 69 ^ 2
  have hr : IsPrimitiveRoot z (2*35) := (primitive_zeta 69).pow (by decide) (by decide)
  let a := skew (35-b) v
  have ha : Polynomial.aeval z (Grid.row 35 a) = 0 := by
    have h := band_eval (N:=69) (by decide) hb v
    rw [hv,Complex.ofReal_zero,eq_comm,mul_eq_zero] at h
    exact h.resolve_left (pow_ne_zero _ ((primitive_zeta 69).ne_zero (by decide)))
  have hat : Polynomial.aeval (-z) (Grid.row 35 (Grid.twist a)) = 0 := by
    rw [← ha,Grid.row_value,Grid.row_value]
    apply sum_congr rfl
    intro i _
    simp only [Grid.twist,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
    rw [mul_comm ((-1:ℂ)^i),mul_assoc,← mul_pow,neg_mul_neg,one_mul]
  have hr' : IsPrimitiveRoot (-z) (5*7) := Grid.neg_primitive (by decide) hr
  have he : Grid.gridEval 5 7 (-z) (cells b v) = 0 :=
    (Grid.eval_slices (by decide) (by decide) (by decide : Nat.Coprime 5 7) hr' _).symm.trans hat
  have h := (Grid.grid_iff (by decide) (by decide) (by decide) hr' _).mp he
  intro i hi j hj x hx y hy
  rw [h i hi j hj,h i hi y hy,h x hx j hj,h x hx y hy]
  ring

def W (sym : Bool) (u : Axes) := let (a,b,c,d,e) := u; Folded.total sym 0 a b c d e

def form (sym : Bool) (u : Axes) : V (Fin 17) :=
  let (a,b,c,d,e) := u
  if sym then ![b+e,(-a)+(-c),a+d,(-b)+(-d),c,(-b)+(-e),a,(-a)+(-e),b+c,(-d),b+d,(-a)+(-c),a+e,(-b),e,(-b)+(-c),a+d]
  else ![(-a)+(-d),(-b)+(-c),(-e),b,a+e,a+c,b+d,d,(-b)+c,(-a)+e,(-a),(-b)+(-e),(-c),b+(-d),a+(-d),a+(-c),b+(-e)]

def coord₀ (v : V (Fin 17)) : Axes := (v 6,-v 13,v 4,-v 9,v 14)
def coord₁ (v : V (Fin 17)) : Axes := (-v 10,v 3,-v 12,v 7,-v 2)

end A60.Seventy
end

noncomputable section
namespace A60.Seventy
open Words Finset Bands Pentads EvenCase Checks Loss
open ThirtyFive (Axes)

theorem opposite_sum (a b : ℤ) : (-a + -b).natAbs = (a+b).natAbs := by omega
theorem opposite_sub (a b : ℤ) : (-a-b).natAbs = (a+b).natAbs := by omega
theorem opposite_diff (a b : ℤ) : (-a + b).natAbs = (a-b).natAbs := by omega

set_option maxHeartbeats 800000 in
theorem form_weight (sym : Bool) (u : Axes) : weight (form sym u) = W sym u := by
  obtain ⟨a,b,c,d,e⟩ := u
  rw [weight,← List.sum_ofFn]
  cases sym
  · rw [show List.ofFn (fun i => (form false (a,b,c,d,e) i).natAbs) =
      [((-a)+(-d)).natAbs,((-b)+(-c)).natAbs,((-e)).natAbs,(b).natAbs,(a+e).natAbs,(a+c).natAbs,(b+d).natAbs,(d).natAbs,((-b)+c).natAbs,((-a)+e).natAbs,((-a)).natAbs,((-b)+(-e)).natAbs,((-c)).natAbs,(b+(-d)).natAbs,(a+(-d)).natAbs,(a+(-c)).natAbs,(b+(-e)).natAbs] from rfl]
    simp only [List.sum_cons,List.sum_nil,W,Folded.total,Folded.pair,Bool.false_eq_true,if_false,add_zero,
      opposite_diff,opposite_sub,← sub_eq_add_neg,Int.natAbs_neg]
    ring!
  · rw [show List.ofFn (fun i => (form true (a,b,c,d,e) i).natAbs) =
      [(b+e).natAbs,((-a)+(-c)).natAbs,(a+d).natAbs,((-b)+(-d)).natAbs,(c).natAbs,((-b)+(-e)).natAbs,(a).natAbs,((-a)+(-e)).natAbs,(b+c).natAbs,((-d)).natAbs,(b+d).natAbs,((-a)+(-c)).natAbs,(a+e).natAbs,((-b)).natAbs,(e).natAbs,((-b)+(-c)).natAbs,(a+d).natAbs] from rfl]
    simp only [List.sum_cons,List.sum_nil,W,Folded.total,Folded.pair,if_true,add_zero,
      opposite_sum,Int.natAbs_neg]
    ring!

end A60.Seventy
end

noncomputable section
namespace A60.Seventy
open Words Finset Bands Pentads EvenCase Checks Loss
open ThirtyFive (Axes)

set_option maxHeartbeats 1800000 in
theorem resolve₀ (v : V (Fin 17)) (hv : freq w₀ v = 0) :
    v = form true (coord₀ v) := by
  have h : Rectangle (cells 1 v) := rectangle 1 (by decide) v hv
  funext i
  fin_cases i
  · change v 0 = (-v 13)+(v 14)
    have hh := h 0 (by decide) 0 (by decide) 2 (by decide) 4 (by decide)
    norm_num [cells,Grid.slices,Grid.posAt,Grid.twist,skew] at hh
    linear_combination (norm := ring!) hh
  · change v 1 = (-(v 6))+(-(v 4))
    have hh := h 3 (by decide) 3 (by decide) 2 (by decide) 4 (by decide)
    norm_num [cells,Grid.slices,Grid.posAt,Grid.twist,skew] at hh
    linear_combination (norm := ring!) -hh
  · change v 2 = (v 6)+(-v 9)
    have hh := h 1 (by decide) 6 (by decide) 2 (by decide) 4 (by decide)
    norm_num [cells,Grid.slices,Grid.posAt,Grid.twist,skew] at hh
    linear_combination (norm := ring!) hh
  · change v 3 = (-(-v 13))+(-(-v 9))
    have hh := h 4 (by decide) 2 (by decide) 2 (by decide) 4 (by decide)
    norm_num [cells,Grid.slices,Grid.posAt,Grid.twist,skew] at hh
    linear_combination (norm := ring!) -hh
  · change v 4 = (v 4)
    rfl
  · change v 5 = (-(-v 13))+(-(v 14))
    have hh := h 0 (by decide) 1 (by decide) 2 (by decide) 4 (by decide)
    norm_num [cells,Grid.slices,Grid.posAt,Grid.twist,skew] at hh
    linear_combination (norm := ring!) -hh
  · change v 6 = (v 6)
    rfl
  · change v 7 = (-(v 6))+(-(v 14))
    have hh := h 1 (by decide) 0 (by decide) 2 (by decide) 4 (by decide)
    norm_num [cells,Grid.slices,Grid.posAt,Grid.twist,skew] at hh
    linear_combination (norm := ring!) -hh
  · change v 8 = (-v 13)+(v 4)
    have hh := h 4 (by decide) 3 (by decide) 2 (by decide) 4 (by decide)
    norm_num [cells,Grid.slices,Grid.posAt,Grid.twist,skew] at hh
    linear_combination (norm := ring!) hh
  · change v 9 = (-(-v 9))
    simp
  · change v 10 = (-v 13)+(-v 9)
    have hh := h 0 (by decide) 2 (by decide) 2 (by decide) 4 (by decide)
    norm_num [cells,Grid.slices,Grid.posAt,Grid.twist,skew] at hh
    linear_combination (norm := ring!) hh
  · change v 11 = (-(v 6))+(-(v 4))
    have hh := h 3 (by decide) 5 (by decide) 2 (by decide) 4 (by decide)
    norm_num [cells,Grid.slices,Grid.posAt,Grid.twist,skew] at hh
    linear_combination (norm := ring!) -hh
  · change v 12 = (v 6)+(v 14)
    have hh := h 1 (by decide) 1 (by decide) 2 (by decide) 4 (by decide)
    norm_num [cells,Grid.slices,Grid.posAt,Grid.twist,skew] at hh
    linear_combination (norm := ring!) hh
  · change v 13 = (-(-v 13))
    simp
  · change v 14 = (v 14)
    rfl
  · change v 15 = (-(-v 13))+(-(v 4))
    have hh := h 0 (by decide) 3 (by decide) 2 (by decide) 4 (by decide)
    norm_num [cells,Grid.slices,Grid.posAt,Grid.twist,skew] at hh
    linear_combination (norm := ring!) -hh
  · change v 16 = (v 6)+(-v 9)
    have hh := h 3 (by decide) 6 (by decide) 2 (by decide) 4 (by decide)
    norm_num [cells,Grid.slices,Grid.posAt,Grid.twist,skew] at hh
    linear_combination (norm := ring!) hh

end A60.Seventy
end

noncomputable section
namespace A60.Seventy
open Words Finset Bands Pentads EvenCase Checks Loss
open ThirtyFive (Axes)

set_option maxHeartbeats 1800000 in
theorem resolve₁ (v : V (Fin 17)) (hv : freq w₁ v = 0) :
    v = form false (coord₁ v) := by
  have h : Rectangle (cells 0 v) := rectangle 0 (by decide) v hv
  funext i
  fin_cases i
  · change v 0 = (-(-v 10))+(-(v 7))
    have hh := h 0 (by decide) 0 (by decide) 1 (by decide) 2 (by decide)
    norm_num [cells,Grid.slices,Grid.posAt,Grid.twist,skew] at hh
    linear_combination (norm := ring!) hh
  · change v 1 = (-(v 3))+(-(-v 12))
    have hh := h 3 (by decide) 3 (by decide) 1 (by decide) 2 (by decide)
    norm_num [cells,Grid.slices,Grid.posAt,Grid.twist,skew] at hh
    linear_combination (norm := ring!) -hh
  · change v 2 = (-(-v 2))
    simp
  · change v 3 = (v 3)
    rfl
  · change v 4 = (-v 10)+(-v 2)
    have hh := h 2 (by decide) 5 (by decide) 1 (by decide) 2 (by decide)
    norm_num [cells,Grid.slices,Grid.posAt,Grid.twist,skew] at hh
    linear_combination (norm := ring!) hh
  · change v 5 = (-v 10)+(-v 12)
    have hh := h 0 (by decide) 1 (by decide) 1 (by decide) 2 (by decide)
    norm_num [cells,Grid.slices,Grid.posAt,Grid.twist,skew] at hh
    linear_combination (norm := ring!) -hh
  · change v 6 = (v 3)+(v 7)
    have hh := h 3 (by decide) 4 (by decide) 1 (by decide) 2 (by decide)
    norm_num [cells,Grid.slices,Grid.posAt,Grid.twist,skew] at hh
    linear_combination (norm := ring!) hh
  · change v 7 = (v 7)
    rfl
  · change v 8 = (-(v 3))+(-v 12)
    have hh := h 4 (by decide) 3 (by decide) 1 (by decide) 2 (by decide)
    norm_num [cells,Grid.slices,Grid.posAt,Grid.twist,skew] at hh
    linear_combination (norm := ring!) hh
  · change v 9 = (-(-v 10))+(-v 2)
    have hh := h 2 (by decide) 6 (by decide) 1 (by decide) 2 (by decide)
    norm_num [cells,Grid.slices,Grid.posAt,Grid.twist,skew] at hh
    linear_combination (norm := ring!) -hh
  · change v 10 = (-(-v 10))
    simp
  · change v 11 = (-(v 3))+(-(-v 2))
    have hh := h 3 (by decide) 5 (by decide) 1 (by decide) 2 (by decide)
    norm_num [cells,Grid.slices,Grid.posAt,Grid.twist,skew] at hh
    linear_combination (norm := ring!) -hh
  · change v 12 = (-(-v 12))
    simp
  · change v 13 = (v 3)+(-(v 7))
    have hh := h 4 (by decide) 4 (by decide) 1 (by decide) 2 (by decide)
    norm_num [cells,Grid.slices,Grid.posAt,Grid.twist,skew] at hh
    linear_combination (norm := ring!) -hh
  · change v 14 = (-v 10)+(-(v 7))
    have hh := h 2 (by decide) 0 (by decide) 1 (by decide) 2 (by decide)
    norm_num [cells,Grid.slices,Grid.posAt,Grid.twist,skew] at hh
    linear_combination (norm := ring!) hh
  · change v 15 = (-v 10)+(-(-v 12))
    have hh := h 0 (by decide) 3 (by decide) 1 (by decide) 2 (by decide)
    norm_num [cells,Grid.slices,Grid.posAt,Grid.twist,skew] at hh
    linear_combination (norm := ring!) -hh
  · change v 16 = (v 3)+(-(-v 2))
    have hh := h 3 (by decide) 6 (by decide) 1 (by decide) 2 (by decide)
    norm_num [cells,Grid.slices,Grid.posAt,Grid.twist,skew] at hh
    linear_combination (norm := ring!) hh

end A60.Seventy
end

noncomputable section
namespace A60.Seventy
open Words Finset Bands Pentads EvenCase Checks Loss
open ThirtyFive (Axes)

def catalogue (sym : Bool) : List Axes :=
  (List.range 5).flatMap fun (a : ℕ) =>
  (List.range 5).flatMap fun (b : ℕ) =>
  (List.range 7).flatMap fun (c : ℕ) =>
  (List.range 7).flatMap fun (d : ℕ) =>
  (List.range 7).flatMap fun (e : ℕ) =>
    let k := Folded.size sym a b c d e
    if k == 0 || k > 10 then [] else [((a:ℤ)-2,(b:ℤ)-2,(c:ℤ)-3,(d:ℤ)-3,(e:ℤ)-3)]

theorem complete (sym : Bool) (u : Axes) (hn : W sym u ≠ 0) (hw : W sym u ≤ 10) :
    u ∈ catalogue sym := by
  obtain ⟨a,b,c,d,e⟩ := u
  have hh := Folded.axis_bounds sym 0 a b c d e
  simp only [add_zero] at hh
  change Folded.total sym 0 a b c d e ≤ 10 at hw
  change Folded.total sym 0 a b c d e ≠ 0 at hn
  simp only [catalogue,List.mem_flatMap,List.mem_range]
  refine ⟨(a+2).toNat,by omega,(b+2).toNat,by omega,(c+3).toNat,by omega,
    (d+3).toNat,by omega,(e+3).toNat,by omega,?_⟩
  simp only [Folded.size_eq,show ((a+2).toNat:ℤ)-2 = a by omega,
    show ((b+2).toNat:ℤ)-2 = b by omega,show ((c+3).toNat:ℤ)-3 = c by omega,
    show ((d+3).toNat:ℤ)-3 = d by omega,show ((e+3).toNat:ℤ)-3 = e by omega,
    beq_iff_eq,Bool.or_eq_true,decide_eq_true_eq,hn,not_lt.mpr hw,false_or,if_false]
  exact List.mem_singleton.mpr rfl

def scan (sym : Bool) (l : List Axes) :=
  let t := l.map (W sym)
  (t.count 5,t.count 7,t.count 8,t.count 9,t.count 10,
    l.all fun u => W sym u == 10 ||
      ((W sym u == 5 || W sym u == 7 || W sym u == 8 || W sym u == 9) &&
       (List.ofFn (form sym u)).all fun y => y.natAbs ≤ 1))

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

theorem census₀ : scan true (catalogue true) = (8,4,18,12,30,true) := by decide +kernel

theorem census₁ : scan false (catalogue false) = (6,4,0,0,42,true) := by decide +kernel

end A60.Seventy
end

noncomputable section
namespace A60.Seventy
open Words Finset Bands Pentads EvenCase Checks Loss
open ThirtyFive (Axes)

variable {S : AddSubgroup ℝ} {w : Fin 17 → Tone 69 S}

def inventory {m : ℕ} (R : Finset (V (Fin m))) (k : ℕ) :=
  (R.filter fun v => weight v = k).card

def listed (sym : Bool) (k : ℕ) := ((catalogue sym).map (W sym)).count k

theorem properties (sym : Bool) (d : V (Fin 17) → Axes)
    (hr : ∀ v, freq w v = 0 → v = form sym (d v)) :
    (∀ v ∈ short w, Legal v) ∧ ∀ k, inventory (short w) k ≤ listed sym k := by
  have hh (v) (hv : v ∈ short w) : d v ∈ catalogue sym ∧ W sym (d v) = weight v := by
    obtain ⟨hw,hz,hn⟩ := mem_short.mp hv
    have he := (form_weight sym (d v)).symm.trans (congrArg weight (hr v hz).symm)
    exact ⟨complete _ _ (by rw [he];exact mt weight_eq_zero.mp hn) (he.le.trans hw),he⟩
  constructor
  · intro v hv
    have hc : (scan sym (catalogue sym)).2.2.2.2.2 = true := by
      cases sym
      · rw [census₁]
      · rw [census₀]
    have hu := List.all_eq_true.mp hc _ (hh v hv).1
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq,
      (hh v hv).2,← hr v (mem_short.mp hv).2.1] at hu
    exact hu.imp_right fun h => ⟨by have := h.1;omega,fun i => h.2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)⟩
  · intro k
    let l := (catalogue sym).filter fun u => W sym u == k
    have he : listed sym k = l.length := by
      rw [listed,List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
      rfl
    rw [he,inventory]
    refine (card_le_card_of_injOn d (t:=l.toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro v hv
      obtain ⟨hv,hk⟩ := mem_filter.mp hv
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨(hh v hv).1,beq_iff_eq.mpr
        ((hh v hv).2.trans hk)⟩)
    · intro v hv u hu hd
      exact (hr v (mem_short.mp (mem_filter.mp hv).1).2.1).trans ((congrArg (form sym) hd).trans
        (hr u (mem_short.mp (mem_filter.mp hu).1).2.1).symm)

end A60.Seventy
end

noncomputable section
namespace A60.Seventy
open Words Finset Bands Pentads EvenCase Checks Loss
open ThirtyFive (Axes)

open Loss
variable {m : ℕ}

theorem sum_tariff (R : Finset (V (Fin m))) (s : ℚ) (hl : ∀ v ∈ R, Legal v) :
    (∑ v ∈ R, tariff m s (weight v)) =
      inventory R 5 * cost5 m s + inventory R 7 * cost7 m s +
      inventory R 8 * cost8 m s + inventory R 9 * cost9 m s +
      inventory R 10 * (1814400 : ℚ) := by
  simp only [inventory,← nsmul_eq_mul,← sum_const,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro v hv
  rcases hl v hv with hw|⟨hw|hw|hw|hw,_⟩ <;> norm_num [hw,tariff]

theorem counts₀ :
    (∀ v ∈ short w₀, Legal v) ∧ inventory (short w₀) 5 ≤ 8 ∧
    inventory (short w₀) 7 ≤ 4 ∧ inventory (short w₀) 8 ≤ 18 ∧
    inventory (short w₀) 9 ≤ 12 ∧ inventory (short w₀) 10 ≤ 30 := by
  obtain ⟨h,b⟩ := properties true coord₀ resolve₀
  exact ⟨h,(b 5).trans_eq (congrArg Prod.fst census₀),
    (b 7).trans_eq (congrArg (fun x => x.2.1) census₀),
    (b 8).trans_eq (congrArg (fun x => x.2.2.1) census₀),
    (b 9).trans_eq (congrArg (fun x => x.2.2.2.1) census₀),
    (b 10).trans_eq (congrArg (fun x => x.2.2.2.2.1) census₀)⟩

theorem counts₁ :
    (∀ v ∈ short w₁, Legal v) ∧ inventory (short w₁) 5 ≤ 6 ∧
    inventory (short w₁) 7 ≤ 4 ∧ inventory (short w₁) 8 ≤ 0 ∧
    inventory (short w₁) 9 ≤ 0 ∧ inventory (short w₁) 10 ≤ 42 := by
  obtain ⟨h,b⟩ := properties false coord₁ resolve₁
  exact ⟨h,(b 5).trans_eq (congrArg Prod.fst census₁),
    (b 7).trans_eq (congrArg (fun x => x.2.1) census₁),
    (b 8).trans_eq (congrArg (fun x => x.2.2.1) census₁),
    (b 9).trans_eq (congrArg (fun x => x.2.2.2.1) census₁),
    (b 10).trans_eq (congrArg (fun x => x.2.2.2.2.1) census₁)⟩

end A60.Seventy
end

noncomputable section
namespace A60.Seventy
open Words Finset Bands Pentads EvenCase Checks Loss
open ThirtyFive (Axes)

theorem budget₀ : combinedCost (short w₀) 0 ≤ 354624000 := by
  obtain ⟨h,a,b,c,d,e⟩ := counts₀
  apply (tariff_bound _ (by decide) _ (.inl rfl) (fun _ => neg_short) h).trans
  rw [sum_tariff _ _ h]
  exact (show ∀ a b c d e : ℕ, a ≤ 8 → b ≤ 4 → c ≤ 18 → d ≤ 12 → e ≤ 30 →
      (a:ℚ)*cost5 17 0 + b*cost7 17 0 + c*cost8 17 0 + d*cost9 17 0 +
      e*1814400 ≤ 354624000 by
    intro a b c d e ha hb hc hd he
    norm_num [cost5,cost7,cost8,cost9]
    linarith only [(show (a:ℚ) ≤ 8 from by exact_mod_cast ha),(show (b:ℚ) ≤ 4 from by exact_mod_cast hb),(show (c:ℚ) ≤ 18 from by exact_mod_cast hc),(show (d:ℚ) ≤ 12 from by exact_mod_cast hd),(show (e:ℚ) ≤ 30 from by exact_mod_cast he)]) _ _ _ _ _ a b c d e

def rest := (short w₁).filter fun r => weight r ≠ 5

theorem rest_bound : combinedCost rest 1 ≤ 117976320 := by
  obtain ⟨h,a,b,c,d,e⟩ := counts₁
  have sub : rest ⊆ short w₁ := filter_subset _ _
  have hl : ∀ v ∈ rest, Legal v := fun v hv => h v (sub hv)
  have hm (k) : inventory rest k ≤ inventory (short w₁) k :=
    card_le_card (filter_subset_filter _ sub)
  have h₅ : inventory rest 5 = 0 := by
    simp [inventory,rest,filter_filter]
  apply (tariff_bound _ (by decide) _ (.inr rfl) (fun _ => by simp [rest]) hl).trans
  rw [sum_tariff _ _ hl,h₅]
  exact (show ∀ b c d e : ℕ, b ≤ 4 → c ≤ 0 → d ≤ 0 → e ≤ 42 →
      ((0:ℕ):ℚ)*cost5 17 1 + b*cost7 17 1 + c*cost8 17 1 + d*cost9 17 1 +
      e*1814400 ≤ 117976320 by
    intro b c d e hb hc hd he
    norm_num [cost5,cost7,cost8,cost9]
    linarith only [(show (b:ℚ) ≤ 4 from by exact_mod_cast hb),(show (c:ℚ) ≤ 0 from by exact_mod_cast hc),(show (d:ℚ) ≤ 0 from by exact_mod_cast hd),(show (e:ℚ) ≤ 42 from by exact_mod_cast he)]) _ _ _ _ ((hm 7).trans b) ((hm 8).trans c) ((hm 9).trans d) ((hm 10).trans e)

end A60.Seventy
end

noncomputable section
namespace A60.Seventy
open Words Finset Bands Pentads EvenCase Checks Loss
open ThirtyFive (Axes)

def axis (i : Fin 3) := coords (m:=17) (t:=3) 7 0 (by decide) rfl rfl i
def row (i : Fin 3) := row5 (axis i)

theorem entry (i j : Fin 3) : row i (axis j 0) = if j = i then 1 else 0 :=
  row_entry 0 7 (by decide) rfl rfl i j

theorem own (i : Fin 3) : row i (axis i 0) = 1 := by simp [entry]

theorem row_info (i : Fin 3) :
    row i ∈ light w₁ ∧ ∀ j, (row i j).natAbs ≤ 1 := by
  have hz : freq w₁ (row i) = 0 :=
    row_vanish (N:=69) (k:=7) (b:=0) rfl (by decide) (by decide) rfl rfl i
  have hw : weight (row i) ≤ 5 := row_bound _
  have hn : row i ≠ 0 := by
    intro h
    have := own i
    simp [h] at this
  have hr : row i ∈ short w₁ := by
    rw [mem_short]
    exact ⟨hw.trans (by decide),hz,hn⟩
  rcases counts₁.1 _ hr with h|⟨h,hu⟩
  · omega
  exact ⟨mem_filter.mpr ⟨hr,by omega⟩,hu⟩

theorem row_shape (i : Fin 3) : shape (row i) = five := by
  rw [unit_shape (row_info i).2,(mem_filter.mp (row_info i).1).2]
  decide +kernel

theorem sum_rows (f : V (Fin 17) → ℚ) :
    (∑ r ∈ light w₁, f r) = ∑ i, (f (row i)+f (-row i)) := by
  have hi : Function.Injective row := by
    intro i j h
    have := own i
    rw [h,entry] at this
    split at this <;> simp_all
  have hn : Function.Injective (fun i => -row i) := neg_injective.comp hi
  have hd : Disjoint (univ.image row) (univ.image fun i => -row i) := by
    rw [Finset.disjoint_left]
    intro _ hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,hj⟩ := mem_image.mp hy
    have := own i
    rw [← hj,Pi.neg_apply,entry] at this
    split at this <;> omega
  have he : light w₁ = univ.image row ∪ univ.image fun i => -row i := by
    symm
    apply eq_of_subset_of_card_le
    · intro r hr
      rcases mem_union.mp hr with h|h <;> obtain ⟨i,_,rfl⟩ := mem_image.mp h
      · exact (row_info i).1
      · simpa only [light,mem_filter,neg_short,weight_neg] using (row_info i).1
    · rw [card_union_of_disjoint hd,card_image_of_injective _ hi,
        card_image_of_injective _ hn,card_univ,Fintype.card_fin]
      exact counts₁.2.1
  rw [he,sum_union hd,sum_image hi.injOn,sum_image hn.injOn,sum_add_distrib]

end A60.Seventy
end

noncomputable section
namespace A60.Seventy
open Words Finset Bands Pentads EvenCase Checks Loss
open ThirtyFive (Axes)

def singleI (x : ℤ) : ℤ := if x = 0 then -201600 else 1691664
def doubleI (x : ℤ) : ℤ := if x = 0 then 40320 else -87360
def pairI (x y : ℤ) : ℤ :=
  if x = 0 then (if y = 0 then 80640 else -73920)
  else if y = 0 then -73920 else if x = y then 1730640 else -80640

theorem single_val (x : ℤ) (h : x.natAbs ≤ 1) :
    singles 17 1 x = singleI x := by
  rw [singles_eq _ _ h]
  norm_num [singleI,freeCost,hitCost,full_111111,full_1111,full_11112,apply_ite]

theorem double_val (x : ℤ) (h : x.natAbs ≤ 1) :
    doublesF 17 1 x = doubleI x := by
  rw [doubles_eq _ _ h]
  norm_num [doubleI,doubleFree,doubleCost,five,full_111112,full_11111,full_11113,apply_ite]

theorem pair_val (x y : ℤ) (hx : x.natAbs ≤ 1) (hy : y.natAbs ≤ 1) :
    pairsF 17 1 x y = pairI x y := by
  rw [pairs_eq _ _ hx hy]
  unfold pairI
  split_ifs <;> norm_num [outside,half,both,opposite,five,full_1111111,full_11111,full_111112,
    full_111,full_11122,full_1112]

theorem axis_eq (a : Fin 17) :
    net w₁ 1 (unit a) = ↑(∑ i, singleI (row i a)) ∧
    net w₁ 1 (unit a + unit a) = ↑(∑ i, doubleI (row i a)) := by
  constructor
  · rw [net,sum_rows,Int.cast_sum]
    apply sum_congr rfl
    intro i _
    rw [response,response,shape_single,shape_single,shape_neg,row_shape,Pi.neg_apply]
    exact single_val _ ((row_info i).2 a)
  · rw [net,sum_rows,Int.cast_sum]
    apply sum_congr rfl
    intro i _
    rw [response,response,shape_dbl,shape_dbl,shape_neg,row_shape,Pi.neg_apply]
    exact double_val _ ((row_info i).2 a)

theorem pair_eq {a b : Fin 17} (hab : a ≠ b) :
    net w₁ 1 (unit a - unit b) = ↑(∑ i, pairI (row i a) (-row i b)) ∧
    net w₁ 1 (unit a + unit b) = ↑(∑ i, pairI (row i a) (row i b)) := by
  constructor
  · rw [net,sum_rows,Int.cast_sum]
    apply sum_congr rfl
    intro i _
    rw [response,response,shape_sub _ hab,shape_sub _ hab,shape_neg,row_shape,Pi.neg_apply,Pi.neg_apply]
    exact pair_val _ (-row i b) ((row_info i).2 a) (by simpa using (row_info i).2 b)
  · rw [net,sum_rows,Int.cast_sum]
    apply sum_congr rfl
    intro i _
    rw [response,response,shape_add _ hab,shape_add _ hab,shape_neg,row_shape,Pi.neg_apply,Pi.neg_apply]
    exact pair_val _ _ ((row_info i).2 a) ((row_info i).2 b)

end A60.Seventy
end

noncomputable section
namespace A60.Seventy
open Words Finset Bands Pentads EvenCase Checks Loss
open ThirtyFive (Axes)

def offI (a b : Fin 17) : ℤ :=
  |(List.ofFn fun i => pairI (row i a) (-row i b)).sum| +
  |(List.ofFn fun i => pairI (row i a) (row i b)).sum|

def costI (a : Fin 17) : ℤ :=
  (List.ofFn fun b => if b < a then offI a b else 0).sum +
  |(List.ofFn fun i => doubleI (row i a)).sum| +
  |(List.ofFn fun i => singleI (row i a)).sum|

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem signed_total : 2 * (List.ofFn costI).sum = 191723040 := by decide +kernel

theorem light_budget : budget (loss w₁ 1) = 191723040 := by
  trans ((2 * (List.ofFn costI).sum : ℤ) : ℚ)
  · rw [budget,← mul_sum,Fintype.sum_sigma,List.sum_ofFn,Int.cast_mul,Int.cast_ofNat,
      Int.cast_sum]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [split_one,costI]
    simp only [List.sum_ofFn,Int.cast_sum,Int.cast_add,Int.cast_abs,loss,(axis_eq a).1,
      (axis_eq a).2]
    congr 2
    refine sum_congr rfl fun b _ => ?_
    split_ifs with h
    · have hab := ne_of_gt h
      rw [twoTests,loss,loss,(pair_eq hab).1,(pair_eq hab).2,offI]
      simp only [List.sum_ofFn,Int.cast_add,Int.cast_abs,Int.cast_sum]
    · exact Int.cast_zero.symm
  · rw [signed_total];norm_num

theorem light_mass : net w₁ 1 0 = -564480 := by
  rw [net,sum_rows]
  simp only [response,zero_sub,shape_neg,row_shape,five,full_11111,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

theorem light_bound : combinedCost (light w₁) 1 = 191158560 := by
  change net w₁ 1 0 + budget (loss w₁ 1) = _
  rw [light_mass,light_budget]
  norm_num

theorem budget₁ : combinedCost (short w₁) 1 ≤ 309134880 := by
  have he : short w₁ = light w₁ ∪ rest := by
    ext v
    simp only [light,rest,mem_union,mem_filter,ne_eq]
    rw [← and_or_left,eq_true (Classical.em (weight v = 5)), and_true]
  have hd : Disjoint (light w₁) rest :=
    disjoint_left.mpr (fun _ h g => (mem_filter.mp g).2 (mem_filter.mp h).2)
  rw [he]
  apply (combined_union _ _ _ hd).trans
  rw [light_bound]
  exact (add_le_add le_rfl rest_bound).trans (by norm_num)

end A60.Seventy
end

noncomputable section
namespace A60.Seventy
open Words Finset Bands Pentads EvenCase Checks Loss
open ThirtyFive (Axes)

theorem valid : Valid 69 := by
  rw [Valid,dif_pos (by decide : 69%2 = 1)]
  constructor
  · refine ⟨6,adjust 17 0,69 * scaleD 17 0,by decide,
      (margin 17 0 (by norm_num) (.inl rfl)).2.1,?_⟩
    rw [evenWeight,if_neg (by decide)]
    apply sufficient (w:=w₀) (.inl rfl) (by decide : (0:ℚ) < 6)
      (by decide) (by decide) (regular counts₀.1)
    apply lt_of_le_of_lt (add_le_add le_rfl budget₀)
    norm_num [massF,adjust,scaleD,err,e0_nil,e0_1,e0_11,e0_2]
  · refine ⟨6,adjust 17 1,69 * scaleD 17 1,by decide,
      (margin 17 1 (by norm_num) (.inr rfl)).2.1,?_⟩
    rw [evenWeight,if_neg (by decide)]
    apply sufficient (w:=w₁) (.inr rfl) (by decide : (0:ℚ) < 6)
      (by decide) (by decide) (regular counts₁.1)
    apply lt_of_le_of_lt (add_le_add le_rfl budget₁)
    norm_num [massF,adjust,scaleD,err,e1_nil,e1_1,e1_11,e1_2]

theorem path69 : SmallLaw 69 := (uniform_of_valid valid).compress

theorem through_108 {N : ℕ} (hn : 2 ≤ N) (hc : NoCollision N) (ht : N ≤ 108) : SmallLaw N := by
  by_cases he : N%2 = 0
  · by_cases hh : N = 34
    · subst N
      exact ThirtyFive.path34
    by_cases h3 : 3 ∣ N+1
    · exact Triples.three_law hn hc h3
    exact OddLines.odd_law hn hc he (by omega)
  by_cases hh : N = 69
  · subst N
    exact path69
  by_cases h3 : 3 ∣ N+1
  · exact Triples.three_law hn hc h3
  exact outside_suffices hn hc (by unfold Interaction;omega)

end A60.Seventy
end
