import A60.Exceptional

/-! The remaining folded grid, and uniform counts for arbitrary odd orders. -/

noncomputable section
namespace A60.Census
open Finset Grid Polynomial
open ThirtyFive (Axes)
open Seventy (W catalogue complete listed)

variable {n p m k i j : ℕ} {z : ℂ} {a b : Row} {sym : Bool}

def axes (a : Row) : Axes :=
  let b := slices 5 7 7 a
  (b 1 0,b 2 0,b 0 1,b 0 2,b 0 3)

def entry (sym : Bool) (u : Axes) (i j : ℕ) : ℤ :=
  let (x,y,t,r,v) := u
  let f := match i with
    | 1 => x | 2 => y | 3 => turn sym y | 4 => turn sym x | _ => 0
  let g := match j with
    | 1 => t | 2 => r | 3 => v | 4 => turn sym v | 5 => turn sym r | 6 => turn sym t | _ => 0
  f+g

theorem cut35 : Cut 5 7 7 := ⟨by decide,by decide,by decide,by decide,by decide,.inl rfl⟩

theorem grid35 (hz : IsPrimitiveRoot z 35) (ha : (folded 35 z sym).ok a) :
    gridEval 5 7 z (slices 5 7 7 a) = 0 :=
  (eval_slices (p:=5) (m:=7) (k:=7) (by decide) (by decide) (by decide) hz a).symm.trans ha.2

theorem read35 (hz : IsPrimitiveRoot z 35) (ha : (folded 35 z sym).ok a)
    (hi : i < 5) (hj : j < 7) : slices 5 7 7 a i j = entry sym (axes a) i j := by
  let b := slices 5 7 7 a
  have h : Reflect (5*7) sym a := ha.1
  have hv : Reflect 7 sym (b 0) := h.center (by decide) (by decide) 7
  have h0 : b 0 0 = 0 := hv.1
  have h₁ : b 4 0 = turn sym (b 1 0) :=
    h.opposite (k:=7) (by decide) (by decide) (by decide) (.inl rfl)
      (i:=1) (by decide) (by decide) (j:=0) (by decide)
  have h₂ : b 3 0 = turn sym (b 2 0) :=
    h.opposite (k:=7) (by decide) (by decide) (by decide) (.inl rfl)
      (i:=2) (by decide) (by decide) (j:=0) (by decide)
  have h₃ : b 0 6 = turn sym (b 0 1) := hv.2 1 (by decide) (by decide)
  have h₄ : b 0 5 = turn sym (b 0 2) := hv.2 2 (by decide) (by decide)
  have h₅ : b 0 4 = turn sym (b 0 3) := hv.2 3 (by decide) (by decide)
  have hr := (grid_iff (p:=5) (m:=7) (by decide) (by decide) (by decide) hz b).mp
    (grid35 hz ha)
  change b i j = _
  rw [hr i hi j hj,h0,sub_zero]
  unfold axes entry
  dsimp only
  congr 1
  · interval_cases i <;> first | rfl | assumption
  · interval_cases j <;> first | rfl | assumption

theorem weight35 (hz : IsPrimitiveRoot z 35) (ha : (folded 35 z sym).ok a) :
    weight 35 a / 2 = W sym (axes a) := by
  let b := slices 5 7 7 a
  have h : Reflect (5*7) sym a := ha.1
  have hv : Reflect 7 sym (b 0) := h.center (by decide) (by decide) 7
  have h₁ : Flip sym b := fun j hj hj' => hv.2 j hj (by omega)
  have ho : orbitWeight b = W sym (axes a) :=
    orbit_formula hz hv.1 sym h₁ 0 (by simpa using grid35 hz ha)
  have hc : weight 7 (b 0) = 2 * ∑ j ∈ range 3, (b 0 (j+1)).natAbs := by
    rw [weight,paired_sum (by decide : Odd 7) (fun j => (b 0 j).natAbs)
      (fun j hj hj' => by rw [hv.2 j hj hj',turn_abs]),hv.1,Int.natAbs_zero,zero_add,smul_eq_mul]
  have hw := cut35.weight_split h
  change weight 35 a = weight 7 (b 0) + 2 * ∑ i ∈ range 2, weight 7 (b (i+1)) at hw
  rw [hc] at hw
  have he : weight 35 a = 2 * orbitWeight b := by
    rw [hw]
    simp only [orbitWeight,weight,sum_range_succ,sum_range_zero,zero_add,Nat.reduceAdd]
    ring
  rw [he,ho,Nat.mul_div_cancel_left _ (by decide)]

end A60.Census
end

noncomputable section
namespace A60.Census
open Finset Grid Polynomial
open ThirtyFive (Axes)
open Seventy (W catalogue complete listed)

variable {n p m k i j : ℕ} {z : ℂ} {a b : Row} {sym : Bool}

def tickets (sym : Bool) (k : ℕ) : ℕ :=
  if k = 5 then (if sym then 8 else 6) else
  if k = 7 then 4 else
  if k = 8 then (if sym then 18 else 0) else
  if k = 9 then (if sym then 12 else 0) else
  if k = 10 then (if sym then 30 else 42) else 0

def tabulate (sym : Bool) :=
  ((List.range 11).all fun k => listed sym k == tickets sym k) &&
  ((catalogue sym).all fun u => (W sym u == 5 || 7 ≤ W sym u) &&
    (W sym u == 10 || (List.range 5).all fun i =>
      (List.range 7).all fun j => (entry sym u i j).natAbs ≤ 1))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem tabs (sym : Bool) : tabulate sym = true := by
  cases sym <;> decide +kernel

theorem ticket_limit (sym : Bool) (k : ℕ) :
    (tickets sym k : ℚ) ≤ (allowance 35 sym).limit k := by
  cases sym <;> norm_num [tickets,allowance,permit,rank,pulse,Size.limit] <;>
    split_ifs <;> norm_num

theorem saved35 (hz : IsPrimitiveRoot z 35) (ha : (folded 35 z sym).ok a)
    (hw : weight 35 a / 2 ≤ 10) (hn : weight 35 a / 2 ≠ 0) :
    axes a ∈ catalogue sym ∧ (weight 35 a / 2 = 5 ∨ 7 ≤ weight 35 a / 2) ∧
    (weight 35 a / 2 = 10 ∨ Small 35 a) := by
  have he := weight35 hz ha
  have hm := complete sym (axes a) (he ▸ hn) (he ▸ hw)
  have hh := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (tabs sym)).2 _ hm
  simp only [Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq,
    decide_eq_true_eq,← he] at hh
  refine ⟨hm,hh.1,hh.2.imp_right ?_⟩
  intro h
  apply small_slices (p:=5) (m:=7) (k:=7) (by decide) (by decide) (by decide)
  intro i hi j hj
  rw [read35 hz ha hi hj]
  exact h i hi j hj

end A60.Census
end

noncomputable section
namespace A60.Census
open Finset Grid Polynomial
open ThirtyFive (Axes)
open Seventy (W catalogue complete listed)

variable {n p m k i j : ℕ} {z : ℂ} {a b : Row} {sym : Bool}

theorem folded35 (hz : IsPrimitiveRoot z 35) (sym : Bool) :
    Fits (folded 35 z sym) (allowance 35 sym) := by
  constructor
  · exact fun _ ha _ hb => folded_zero (by decide) ha hb
  · intro a ha hw
    by_cases ht : weight 35 a / 2 = 0
    · exact Or.inl ht
    exact Or.inr (saved35 hz ha hw ht).2.1
  · intro a ha hw
    change weight 35 a / 2 < 10 at hw
    by_cases ht : weight 35 a / 2 = 0
    · have he := Reflect.even ha.1 (by decide)
      intro i hi
      rw [zero_entry (show weight 35 a = 0 by omega) i hi]
      decide
    exact (saved35 hz ha hw.le ht).2.2.resolve_left hw.ne
  · intro k hk hk'
    let t := (catalogue sym).filter fun u => W sym u == k
    have hl : listed sym k = t.length := by
      rw [listed,List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
      rfl
    have he := beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (tabs sym)).1 k
      (List.mem_range.mpr (by omega)))
    have hc : (t.toFinset.card : ℚ) ≤ tickets sym k := by
      rw [← he,hl]
      exact_mod_cast List.toFinset_card_le t
    apply Cap.from_codes t.toFinset (hc.trans (ticket_limit sym k)) axes
    · rintro a ⟨ha,hv⟩
      change weight 35 a / 2 = k at hv
      exact List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨(saved35 hz ha (by omega) (by omega)).1,beq_iff_eq.mpr ((weight35 hz ha).symm.trans hv)⟩)
    · intro a ha b hb hv
      apply read_slices (p:=5) (m:=7) (k:=7) (by decide) (by decide) (by decide)
      intro i hi
      apply read_eq.mpr
      intro j hj
      rw [read35 hz ha.1 hi hj,read35 hz hb.1 hi hj,hv]

theorem folded_odd (hn : 0 < n) (h₂ : ¬2 ∣ n) (h₃ : ¬3 ∣ n)
    (hz : IsPrimitiveRoot z n) (sym : Bool) :
    Fits (folded n z sym) (allowance n sym) :=
  folded_induction folded35 hn h₂ h₃ hz sym

end A60.Census
end
