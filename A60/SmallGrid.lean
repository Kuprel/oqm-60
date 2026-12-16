import A60.Grid
import A60.Folded

/-! Kernels on one or two distinct prime factors. -/
noncomputable section
namespace A60.Grid
open Finset Polynomial
variable {p m : ℕ} {z : ℂ}

theorem prime_row_iff (hp : p.Prime) (hz : IsPrimitiveRoot z p) (a b : ℕ → ℤ) :
    aeval z (row p a) = aeval z (row p b) ↔
      ∀ i, i < p → a i - b i = a 0 - b 0 := by
  have hz' : IsPrimitiveRoot z (p*1) := by simpa
  have h := slice_iff hp (m := 1) (by decide) (by simp) hz' (fun i => C (a i - b i))
  simp only [aeval_C, algebraMap_int_eq, Int.coe_castRingHom, Int.cast_inj, pow_one] at h
  rw [← sub_eq_zero, ← h]
  simp only [row, map_sum, map_mul, map_pow, aeval_X, aeval_C, algebraMap_int_eq,
    Int.coe_castRingHom, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

def gridEval (p m : ℕ) (z : ℂ) (a : ℕ → ℕ → ℤ) :=
  ∑ i ∈ range p, aeval (z^p) (row m (a i)) * (z^m)^i

theorem grid_iff (hp : p.Prime) (hm : m.Prime) (hc : p.Coprime m)
    (hz : IsPrimitiveRoot z (p*m)) (a : ℕ → ℕ → ℤ) :
    gridEval p m z a = 0 ↔
      ∀ i, i < p → ∀ j, j < m → a i j = a i 0 + a 0 j - a 0 0 := by
  have hr : IsPrimitiveRoot (z^p) m := hz.pow (Nat.mul_pos hp.pos hm.pos) rfl
  unfold gridEval
  rw [slice_iff hp hm.pos hc hz]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  rw [prime_row_iff hm hr]
  exact forall_congr' fun j => forall_congr' fun _ => by omega

end A60.Grid
end

namespace A60.Grid
open Finset Polynomial
variable {p m : ℕ} {z : ℂ}

theorem grid_target_iff (hp : p.Prime) (hm : m.Prime) (hc : p.Coprime m)
    (hz : IsPrimitiveRoot z (p*m)) (a : ℕ → ℕ → ℤ) (ha : a 0 0 = 0) (r : ℤ) :
    gridEval p m z a = r ↔
      ∀ i, i < p → i ≠ 0 → ∀ j, j < m → j ≠ 0 → a i j = a i 0 + a 0 j + r := by
  let b := fun i j => a i j - (if i = 0 ∧ j = 0 then r else 0)
  have hrow (i) : row m (b i) = row m (a i) - (if i = 0 then C r else 0) := by
    by_cases hi : i = 0
    · simp [row, b, hi, map_sub, sub_mul, Finset.sum_sub_distrib, apply_ite C,
        ite_mul, hm.pos]
    · simp [row,b,hi]
  have hsub : gridEval p m z b = gridEval p m z a - r := by
    simp [gridEval, hrow, sub_mul, Finset.sum_sub_distrib, apply_ite (aeval (z^p)),
      ite_mul, hp.pos]
  rw [← sub_eq_zero, ← hsub, grid_iff hp hm hc hz]
  constructor
  · intro h i hi hin j hj hjn
    simpa [b, hin, hjn, ha] using h i hi j hj
  · intro h i hi j hj
    by_cases hi' : i = 0
    · simp [hi',add_comm]
    by_cases hj' : j = 0
    · simp [hj']
    simp [b, hi', hj', ha, h i hi hi' j hj hj']

end A60.Grid

namespace A60.Folded

/-- Integer weight on the 17 representatives. The last twelve are the
    off-axis pairs. For a symmetric representation of one, r = 1. -/
def pair (sym : Bool) (r x y : ℤ) : ℕ :=
  (x+y+r).natAbs + (if sym then (x+y+r).natAbs else (x-y+r).natAbs)

def total (sym : Bool) (r a b c d e : ℤ) : ℕ :=
  a.natAbs + b.natAbs + c.natAbs + d.natAbs + e.natAbs +
    (pair sym r a c + pair sym r a d + pair sym r a e) +
    (pair sym r b c + pair sym r b d + pair sym r b e)

theorem pair_bounds (sym : Bool) (r x y : ℤ) :
    (x+r).natAbs ≤ y.natAbs + pair sym r x y ∧
    (y+r).natAbs ≤ x.natAbs + pair sym r x y := by
  unfold pair
  omega

theorem axis_bounds (sym : Bool) (r a b c d e : ℤ) :
    let W := total sym r a b c d e
    a.natAbs + 3*(a+r).natAbs ≤ W ∧ b.natAbs + 3*(b+r).natAbs ≤ W ∧
    c.natAbs + 2*(c+r).natAbs ≤ W ∧ d.natAbs + 2*(d+r).natAbs ≤ W ∧
    e.natAbs + 2*(e+r).natAbs ≤ W := by
  have h₁ := pair_bounds sym r a c
  have h₂ := pair_bounds sym r a d
  have h₃ := pair_bounds sym r a e
  have h₄ := pair_bounds sym r b c
  have h₅ := pair_bounds sym r b d
  have h₆ := pair_bounds sym r b e
  dsimp only [total]
  omega

theorem dist_eq (x y : ℕ) : dist x y = ((x:ℤ) - y).natAbs := by
  unfold dist
  omega

theorem pair_eq (sym : Bool) (x y : ℕ) :
    entry sym x y = pair sym 0 ((x:ℤ)-2) ((y:ℤ)-3) := by
  cases sym <;> simp only [entry, pair, Bool.false_eq_true, if_true, if_false, dist_eq] <;> omega

theorem size_eq (sym : Bool) (a b c d e : ℕ) :
    size sym a b c d e =
      total sym 0 ((a:ℤ)-2) ((b:ℤ)-2) ((c:ℤ)-3) ((d:ℤ)-3) ((e:ℤ)-3) := by
  simp only [total, size, entries, pair_eq, dist_eq, Nat.cast_ofNat]

theorem repr_eq (a b c d e : ℕ) :
    reprSize a b c d e =
      total true 1 ((a:ℤ)-2) ((b:ℤ)-2) ((c:ℤ)-2) ((d:ℤ)-2) ((e:ℤ)-2) := by
  have h (x y : ℕ) : pair true 1 ((x:ℤ)-2) ((y:ℤ)-2) = 2 * dist (x+y) 3 := by
    simp only [pair, if_true, dist_eq]
    omega
  simp only [total, h, reprSize, dist_eq, Nat.cast_ofNat]
  ring

end A60.Folded

namespace A60.Folded

theorem represent_one (a b c d e : ℤ) (hw : total true 1 a b c d e ≤ 5) :
    (a = -1 ∧ b = -1 ∧ c = 0 ∧ d = 0 ∧ e = 0) ∨
    (a = 0 ∧ b = 0 ∧ c = -1 ∧ d = -1 ∧ e = -1) := by
  have h := axis_bounds true 1 a b c d e
  dsimp only at h
  let f (x : ℤ) := (x+2).toNat
  have hs : reprSize (f a) (f b) (f c) (f d) (f e) ≤ 5 := by
    rw [repr_eq, show (f a : ℤ)-2 = a by unfold f; omega,
      show (f b : ℤ)-2 = b by unfold f; omega,
      show (f c : ℤ)-2 = c by unfold f; omega,
      show (f d : ℤ)-2 = d by unfold f; omega,
      show (f e : ℤ)-2 = e by unfold f; omega]
    exact hw
  have hm : (f a, f b, f c, f d, f e) ∈ reps := by
    simp only [reps, List.mem_flatMap, List.mem_range]
    refine ⟨f a, by unfold f; omega, f b, by unfold f; omega,
      f c, by unfold f; omega, f d, by unfold f; omega, f e, by unfold f; omega, ?_⟩
    rw [if_pos hs]
    exact List.mem_singleton.mpr rfl
  rw [repr_table] at hm
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, f] at hm
  omega

theorem in_table (sym : Bool) (a b c d e : ℤ)
    (hn : total sym 0 a b c d e ≠ 0) (hw : total sym 0 a b c d e ≤ 10) :
    let k := total sym 0 a b c d e
    k ∈ table sym ∨ 11 ∈ table sym := by
  have h := axis_bounds sym 0 a b c d e
  simp only [add_zero] at h
  let f (x : ℤ) := (x+2).toNat
  let g (x : ℤ) := (x+3).toNat
  have hs : size sym (f a) (f b) (g c) (g d) (g e) = total sym 0 a b c d e := by
    rw [size_eq, show (f a : ℤ)-2 = a by unfold f; omega,
      show (f b : ℤ)-2 = b by unfold f; omega,
      show (g c : ℤ)-3 = c by unfold g; omega,
      show (g d : ℤ)-3 = d by unfold g; omega,
      show (g e : ℤ)-3 = e by unfold g; omega]
  have hm (k) (hk : k ∈ record sym (f a) (f b) (g c) (g d) (g e)) : k ∈ table sym := by
    simp only [table, List.mem_flatMap, List.mem_range]
    exact ⟨f a, by unfold f; omega, f b, by unfold f; omega,
      g c, by unfold g; omega, g d, by unfold g; omega, g e, by unfold g; omega, hk⟩
  simp only [record, hs, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq,
      hn, false_or, not_lt.mpr hw, if_false] at hm
  split at hm
  · exact Or.inl (hm _ (List.mem_singleton.mpr rfl))
  · exact Or.inr (hm _ (List.mem_singleton.mpr rfl))

end A60.Folded

namespace A60.Folded

theorem short_weights (sym : Bool) (a b c d e : ℤ)
    (hn : total sym 0 a b c d e ≠ 0) (hw : total sym 0 a b c d e ≤ 10) :
    let k := total sym 0 a b c d e
    k = 5 ∨ 7 ≤ k := by
  have h : (table sym).all (fun n => n == 5 || (7 ≤ n && n ≤ 10)) = true := by
    cases sym
    · exact congrArg (fun s => s.2.2.2.2.2.2) skew_counts
    · exact congrArg (fun s => s.2.2.2.2.2.2) sym_counts
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  rcases in_table sym a b c d e hn hw with hm|hm
  · have he := h _ hm
    dsimp only
    omega
  · have he := h _ hm
    omega

end A60.Folded

noncomputable section
namespace A60.Grid
open A60.Folded

def orbitWeight (a : ℕ → ℕ → ℤ) : ℕ :=
  (a 1 0).natAbs + (a 2 0).natAbs + (a 0 1).natAbs + (a 0 2).natAbs + (a 0 3).natAbs +
    ((a 1 1).natAbs + (a 1 6).natAbs + ((a 1 2).natAbs + (a 1 5).natAbs) +
     ((a 1 3).natAbs + (a 1 4).natAbs)) +
    ((a 2 1).natAbs + (a 2 6).natAbs + ((a 2 2).natAbs + (a 2 5).natAbs) +
     ((a 2 3).natAbs + (a 2 4).natAbs))

variable {z : ℂ} {a : ℕ → ℕ → ℤ}

/-- On the seven-axis the omitted representatives are related to the
    chosen ones by the indicated symmetry. -/
def Flip (sym : Bool) (a : ℕ → ℕ → ℤ) :=
  ∀ j, 1 ≤ j → j ≤ 3 → a 0 (7-j) = if sym then a 0 j else -a 0 j

theorem orbit_formula (hz : IsPrimitiveRoot z 35) (ha : a 0 0 = 0)
    (sym : Bool) (hs : Flip sym a) (r : ℤ) (hr : gridEval 5 7 z a = r) :
    orbitWeight a = total sym r (a 1 0) (a 2 0) (a 0 1) (a 0 2) (a 0 3) := by
  have h := (grid_target_iff (p := 5) (m := 7) (by decide) (by decide)
    (by decide) hz a ha r).mp hr
  have hpair (i j) (hi : 1 ≤ i) (hi' : i ≤ 2) (hj : 1 ≤ j) (hj' : j ≤ 3) :
      (a i j).natAbs + (a i (7-j)).natAbs = pair sym r (a i 0) (a 0 j) := by
    rw [h i (by omega) (by omega) j (by omega) (by omega),
      h i (by omega) (by omega) (7-j) (by omega) (by omega), hs j hj hj']
    cases sym <;> simp [pair, sub_eq_add_neg]
  unfold orbitWeight total
  rw [hpair 1 1 (by decide) (by decide) (by decide) (by decide),
      hpair 1 2 (by decide) (by decide) (by decide) (by decide),
      hpair 1 3 (by decide) (by decide) (by decide) (by decide),
      hpair 2 1 (by decide) (by decide) (by decide) (by decide),
      hpair 2 2 (by decide) (by decide) (by decide) (by decide),
      hpair 2 3 (by decide) (by decide) (by decide) (by decide)]

theorem folded_one (hz : IsPrimitiveRoot z 35) (ha : a 0 0 = 0)
    (hs : Flip true a) (hr : gridEval 5 7 z a = 1) (hw : orbitWeight a ≤ 5) :
    (a 1 0 = -1 ∧ a 2 0 = -1 ∧ a 0 1 = 0 ∧ a 0 2 = 0 ∧ a 0 3 = 0) ∨
    (a 1 0 = 0 ∧ a 2 0 = 0 ∧ a 0 1 = -1 ∧ a 0 2 = -1 ∧ a 0 3 = -1) := by
  rw [orbit_formula hz ha true hs 1 (by simpa using hr)] at hw
  exact represent_one _ _ _ _ _ hw

theorem folded_short (hz : IsPrimitiveRoot z 35) (ha : a 0 0 = 0)
    (sym : Bool) (hs : Flip sym a) (hr : gridEval 5 7 z a = 0)
    (hn : orbitWeight a ≠ 0) (hw : orbitWeight a ≤ 10) :
    orbitWeight a = 5 ∨ 7 ≤ orbitWeight a := by
  rw [orbit_formula hz ha sym hs 0 (by simpa using hr)] at hn hw ⊢
  exact short_weights _ _ _ _ _ _ hn hw

end A60.Grid
end

namespace A60.Grid
open Finset

theorem unit_at {n : ℕ} (a : ℕ → ℤ) (hw : weight n a = 1) :
    ∃ j < n, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
       ∀ k, k < n → a k = if k = j then s else 0 := by
  have hn : ∃ j ∈ range n, a j ≠ 0 := by
    by_contra! h
    have he : weight n a = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [h i hi]
    omega
  obtain ⟨j,hj,h⟩ := hn
  have h₁ := Int.natAbs_pos.mpr h
  have he := Finset.sum_erase_add (range n) (fun i => (a i).natAbs) hj
  unfold weight at hw
  have hz : (∑ i ∈ (range n).erase j, (a i).natAbs) = 0 := by omega
  refine ⟨j, mem_range.mp hj, a j, by omega, ?_⟩
  intro k hk
  split
  · subst k
    rfl
  · rename_i hne
    have h₀ := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (a i).natAbs)).mp
      hz k (mem_erase.mpr ⟨hne,mem_range.mpr hk⟩)
    exact Int.natAbs_eq_zero.mp h₀

theorem shifted_weight (a : ℕ → ℤ) {j : ℕ} (hj : j < 5) (s t : ℤ)
    (he : ∀ k, k < 5 → a k = (if k = j then s else 0) + t) :
    weight 5 a = (s+t).natAbs + 4*t.natAbs := by
  unfold weight
  rw [← Finset.sum_erase_add _ _ (mem_range.mpr hj), he j hj, if_pos rfl,
    Finset.sum_congr (s₂ := (range 5).erase j) rfl
      (g := fun _ => t.natAbs) (fun i hi => by
        rw [he i (mem_range.mp (mem_erase.mp hi).2), if_neg (mem_erase.mp hi).1, zero_add])]
  simp [card_erase_of_mem (mem_range.mpr hj), add_comm]

theorem one_change (s : ℤ) (hs : s = 1 ∨ s = -1) (t : ℕ → ℤ)
    (hw : (∑ i ∈ range 7, ((s+t i).natAbs + 4*(t i).natAbs)) ≤ 10) :
    (∀ i, i < 7 → t i = 0) ∨
      ∃ j < 7, ∀ i, i < 7 → t i = if i = j then -s else 0 := by
  let f (i : ℕ) := (s+t i).natAbs + 4*(t i).natAbs
  have h₁ (i) : 1 ≤ f i := by unfold f; omega
  have lo (I : Finset ℕ) : I.card ≤ ∑ i ∈ I, f i := by
    simpa using sum_le_sum (s := I) (f := fun _ => 1) (g := f) (fun i _ => h₁ i)
  by_cases h : ∀ i, i < 7 → t i = 0
  · exact Or.inl h
  push Not at h
  obtain ⟨j,hj,hne⟩ := h
  have hj' := mem_range.mpr hj
  have e := sum_erase_add (range 7) f hj'
  have hc : ((range 7).erase j).card = 6 := by simp [card_erase_of_mem hj']
  have hl := lo ((range 7).erase j)
  change (∑ i ∈ range 7, f i) ≤ 10 at hw
  have hjf : f j = 4 ∧ t j = -s := by
    have hle : f j ≤ 4 := by omega
    unfold f at hle ⊢
    omega
  refine Or.inr ⟨j,hj,?_⟩
  intro i hi
  split
  · subst i
    exact hjf.2
  · rename_i hne'
    have hi' := mem_erase.mpr ⟨hne',mem_range.mpr hi⟩
    have hi₁ := sum_erase_add ((range 7).erase j) f hi'
    have hi₂ := lo (((range 7).erase j).erase i)
    rw [card_erase_of_mem hi',hc] at hi₂
    have hle : f i ≤ 1 := by omega
    unfold f at hle
    omega

end A60.Grid

namespace A60.Grid
open Finset Polynomial

/-- Every short ordinary relation is a sum of constant rows, one
    column, or a column minus one crossing row, with an overall sign. -/
theorem ordinary_short {z : ℂ} (hz : IsPrimitiveRoot z 35) (a : ℕ → ℕ → ℤ)
    (hw : (∑ i ∈ range 7, weight 5 (a i)) ≤ 10)
    (he : gridEval 7 5 z a = 0) :
    (∀ i, i < 7 → ∀ k, k < 5 → a i k = a i 0) ∨
    ∃ j < 5, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ((∀ i, i < 7 → ∀ k, k < 5 → a i k = if k = j then s else 0) ∨
       ∃ r < 7, ∀ i, i < 7 → ∀ k, k < 5 →
         a i k = (if k = j then s else 0) - (if i = r then s else 0)) := by
  have heq := (grid_iff (p := 7) (m := 5) (by decide) (by decide)
    (by decide) hz a).mp he
  obtain ⟨u,hu,hwu⟩ := sparse_row (p := 7) (fun i => weight 5 (a i)) 2 (by omega)
  by_cases h : weight 5 (a u) = 0
  · left
    have hv (k) (hk : k < 5) : a u k = 0 := by
      have hne := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (a u i).natAbs)).mp
        h k (mem_range.mpr hk)
      exact Int.natAbs_eq_zero.mp hne
    intro i hi k hk
    have h₁ := heq i hi k hk
    have h₂ := heq u hu k hk
    have h₃ := hv k hk
    have h₄ := hv 0 (by decide)
    omega
  obtain ⟨j,hj,s,hs,he'⟩ := unit_at (a u) (n := 5) (by omega)
  let t (i : ℕ) := a i 0 - a u 0
  have hshift (i) (hi : i < 7) (k) (hk : k < 5) :
      a i k = (if k = j then s else 0) + t i := by
    rw [← he' k hk]
    have h₁ := heq i hi k hk
    have h₂ := heq u hu k hk
    unfold t
    omega
  have hcost := sum_congr (s₁ := range 7) rfl
    (fun i hi => shifted_weight (a i) hj s (t i) (hshift i (mem_range.mp hi)))
  rw [hcost] at hw
  refine Or.inr ⟨j,hj,s,hs,?_⟩
  rcases one_change s hs t hw with hzero | ⟨r,hr,hcross⟩
  · left
    intro i hi k hk
    rw [hshift i hi k hk, hzero i hi, add_zero]
  · right
    refine ⟨r,hr,?_⟩
    intro i hi k hk
    rw [hshift i hi k hk, hcross i hi]
    split_ifs <;> omega

end A60.Grid
