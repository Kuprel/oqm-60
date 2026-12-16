import A60.Seven

/-! Disjoint signed five-term relations in a band of an even modulus. -/

noncomputable section
namespace A60.Pentads
open Words Words.Table Finset EvenCase Multiplier Bands
variable {m N b k t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

/-- A set of t disjoint relations of weight five. Each one is oriented
    to have coefficient one at its own distinguished coordinate. -/
structure Family (w : Fin m → Tone N S) (t : ℕ) where
  joint : Joint 5 w
  blocks : m / 5 = t
  basis : Fin t → V (Fin m)
  pivot : Fin t → Fin m
  entry : ∀ i j, basis i (pivot j) = if j = i then 1 else 0
  vanishes : ∀ i, freq w (basis i) = 0
  bound : ∀ i, weight (basis i) ≤ 5

theorem geom_ten {z : ℂ} (h : IsPrimitiveRoot z 10) :
    1 - z + z^2 - z^3 + z^4 = 0 := by
  have h₁ : IsPrimitiveRoot (z^5) 2 := h.pow (by decide) rfl
  have h₂ := h₁.geom_sum_eq_zero (by decide)
  rw [show 2 = 1+1 by decide,sum_range_succ,sum_range_one,pow_zero,pow_one] at h₂
  have hn : 1+z ≠ 0 := by
    intro hz
    have he : z = -1 := by linear_combination hz
    have hd := h.dvd_of_pow_eq_one 2 (by rw [he];norm_num)
    exact absurd hd (by decide)
  apply mul_left_cancel₀ hn
  linear_combination h₂

def coords (k b : ℕ) (hb : b ≤ 1) (hm : m = (5*k-b)/2) (ht : t = m/5) (i : Fin t) (j : Fin 5) : Fin m :=
  ⟨if j.val = 0 then i.val else if j.val = 1 then i.val+k else if j.val = 2 then i.val+2*k
   else if j.val = 3 then 2*k-1-b-i.val else k-1-b-i.val,by split_ifs <;> omega⟩

def row5 (u : Fin 5 → Fin m) : V (Fin m) :=
  unit (u 0) - unit (u 1) + unit (u 2) + unit (u 3) - unit (u 4)

theorem row_bound (u : Fin 5 → Fin m) : weight (row5 u) ≤ 5 := by
  unfold row5
  apply (weight_sub _ _).trans
  have ha := weight_sub (unit (u 0)) (unit (u 1))
  have hb := weight_add (unit (u 0)-unit (u 1)) (unit (u 2))
  have hc := weight_add (unit (u 0)-unit (u 1)+unit (u 2)) (unit (u 3))
  simp only [weight_unit] at *
  omega

theorem row_entry (b k : ℕ) (hb : b ≤ 1) (hm : m = (5*k-b)/2) (ht : t = m/5)
    (i j : Fin t) :
    row5 (coords k b hb hm ht i) (coords k b hb hm ht j 0) = if j = i then 1 else 0 := by
  simp only [row5,Pi.add_apply,Pi.sub_apply,unit,Fin.ext_iff,coords]
  norm_num
  split_ifs <;> omega

end A60.Pentads
end

noncomputable section
namespace A60.Pentads
open Words Words.Table Finset EvenCase Multiplier Bands
variable {m N b k t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

def pol (z : ℂ) (r i : ℕ) := z^i - z^(r-1-i)

theorem pol_sum {z : ℂ} (hz : IsPrimitiveRoot (z^k) 10)
    {i : ℕ} (hi : i+b+1 ≤ k) :
    pol z (5*k-b) i - pol z (5*k-b) (i+k) + pol z (5*k-b) (i+2*k)
      + pol z (5*k-b) (2*k-1-b-i) - pol z (5*k-b) (k-1-b-i) = 0 := by
  let j := k-1-b-i
  have hj : j = k-1-b-i := rfl
  unfold pol
  rw [show 5*k-b-1-i = j+k*4 by omega,
    show 5*k-b-1-(i+k) = j+k*3 by omega,show 5*k-b-1-(i+2*k) = j+k*2 by omega,
    show 5*k-b-1-(2*k-1-b-i) = i+k*3 by omega,show 5*k-b-1-(k-1-b-i) = i+k*4 by omega,
    show 2*k-1-b-i = j+k by omega, ← hj,show i+2*k = i+k*2 by omega]
  simp only [pow_add,pow_mul]
  linear_combination (z^i-z^j)*geom_ten hz

open Checks
theorem row_vanish (hn : N+1 = 2*(5*k)) (he : N%2 = 1) (hb : b ≤ 1)
    (hm : count N b = (5*k-b)/2) (ht : t = count N b / 5) (i : Fin t) :
    freq (evenList N b he hb) (row5 (coords k b hb hm ht i)) = 0 := by
  have hz : IsPrimitiveRoot (zeta N ^ 2) (N+1) := (primitive_zeta N).pow (by omega) rfl
  have hz' : IsPrimitiveRoot ((zeta N ^ 2)^k) 10 := hz.pow (by omega) (by omega)
  have hl (j : Fin 5) :
      ((evenList N b he hb (coords k b hb hm ht i j)).freq : ℂ) =
      zeta N^(b+1) * pol (zeta N^2) (5*k-b) (coords k b hb hm ht i j).val := by
    rw [band_label,show (N+1)/2 = 5*k by omega]
    rfl
  apply Complex.ofReal_injective
  simp only [row5,freq_sub,freq_add,freq_unit,Complex.ofReal_sub,Complex.ofReal_add,
    Complex.ofReal_zero,hl,← mul_sub,← mul_add]
  exact mul_eq_zero_of_right _ (pol_sum hz' (by omega : i.val+b+1 ≤ k))

def of_band (hn : N+1 = 2*(5*k)) (he : N%2 = 1) (hb : b ≤ 1) (hf : Grid.Apart 5 k) :
    Family (evenList N b he hb) (count N b / 5) :=
  let hm : count N b = (5*k-b)/2 := by unfold count;omega
  ⟨isolated he hb hn (by decide) (by decide) hf, rfl,
    fun i => row5 (coords k b hb hm rfl i),fun j => coords k b hb hm rfl j 0,
    row_entry b k hb hm rfl,row_vanish hn he hb hm rfl,fun _ => row_bound _⟩

end A60.Pentads
end

noncomputable section
namespace A60.Pentads
open Words Words.Table Finset EvenCase Multiplier Bands
variable {m N b k t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

namespace Family

variable (e : Family w t)

theorem ne (i : Fin t) : e.basis i ≠ 0 := by
  intro h
  have := e.entry i i
  simp [h] at this

theorem wt (i : Fin t) : weight (e.basis i) = 5 := by
  have hw := e.bound i
  have h := e.joint.support (by omega) (e.vanishes i) (e.ne i)
  have := card_active (e.basis i)
  omega

def block (i : Fin t) := active (e.basis i)

theorem block_info (i : Fin t) :
    (e.block i).card = 5 ∧ ∀ j, (e.basis i j).natAbs ≤ 1 :=
  e.joint.units (by rw [e.wt];decide) (e.vanishes i) (e.wt i) (e.ne i)

theorem at_pivot (i : Fin t) : e.basis i (e.pivot i) = 1 := by simp [e.entry]

theorem line_in (i : Fin t) : e.basis i ∈ short w :=
  mem_short.mpr ⟨(e.bound i).trans (by decide),e.vanishes i,e.ne i⟩

theorem proportional {r : V (Fin m)} (hr : r ∈ short w) (i : Fin t) {j : Fin m}
    (hj : j ∈ e.block i) : r j = r (e.pivot i) * e.basis i j := by
  let c := r (e.pivot i)
  let L := (e.block i).filter fun l => r l = c * e.basis i l
  obtain ⟨hw,hz,_⟩ := mem_short.mp hr
  have hd := e.joint (e.basis i) r (by rw [e.wt];decide) hw (e.vanishes i) hz
    (fun x y => if x ≠ 0 ∧ y = c*x then (1:ℤ) else 0) (by simp) (by simp)
  have he : (∑ l, if e.basis i l ≠ 0 ∧ r l = c*e.basis i l then (1:ℤ) else 0) =
      (L.card:ℤ) := by
    rw [← sum_filter]
    simp [L,block,active,filter_filter]
  rw [he] at hd
  have hn : e.pivot i ∈ L := by simp [L,block,e.at_pivot,c]
  have hl := Nat.le_of_dvd (card_pos.mpr ⟨_,hn⟩) (show 5 ∣ L.card by exact_mod_cast hd)
  have heq := eq_of_subset_of_card_le (show L ⊆ e.block i from filter_subset _ _)
    ((e.block_info i).1.le.trans hl)
  exact (mem_filter.mp (show j ∈ L from heq.symm ▸ hj)).2

theorem disjoint : Set.PairwiseDisjoint (↑(univ : Finset (Fin t))) e.block := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro a ha hb
  have h := e.proportional (e.line_in j) i ha
  rw [e.entry j i,if_neg hij,zero_mul] at h
  exact (mem_active.mp hb) h

def full := univ.biUnion e.block

theorem card_full : e.full.card = t*5 := by
  rw [full,card_biUnion e.disjoint]
  simp [(e.block_info _).1]

end Family

end A60.Pentads
end

noncomputable section
namespace A60.Pentads
open Words Words.Table Finset EvenCase Multiplier Bands
variable {m N b k t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

namespace Family
variable (e : Family w t)

theorem abs_entry (i : Fin t) {j : Fin m} (hj : j ∈ e.block i) :
    (e.basis i j).natAbs = 1 := by
  have := mem_active.mp hj
  have := (e.block_info i).2 j
  omega

theorem block_abs {r : V (Fin m)} (hr : r ∈ short w) (i : Fin t) {j : Fin m}
    (hj : j ∈ e.block i) : (r j).natAbs = (r (e.pivot i)).natAbs := by
  rw [e.proportional hr i hj,Int.natAbs_mul,e.abs_entry i hj,mul_one]

theorem off_small : (univ \ e.full).card < 5 := by
  rw [card_sdiff_of_subset (subset_univ _),e.card_full,card_univ,Fintype.card_fin]
  have := e.blocks
  omega

theorem within {r : V (Fin m)} (hr : r ∈ short w) : active r ⊆ e.full := by
  obtain ⟨hw,hz,_⟩ := mem_short.mp hr
  have hd := e.joint.support_dvd hw hz
  have he : 5 ∣ (active r ∩ e.full).card := by
    have hs : (active r ∩ e.full).card =
        ∑ i ∈ e.full, if r i ≠ 0 then 1 else 0 := by
      rw [← sum_filter]
      have hf : e.full.filter (fun i => r i ≠ 0) = active r ∩ e.full := by
        ext i
        simp [and_comm]
      simp [hf]
    rw [hs,full,sum_biUnion e.disjoint]
    apply dvd_sum
    intro i _
    by_cases hi : r (e.pivot i) = 0
    · have h0 (j : Fin m) (hj : j ∈ e.block i) : r j = 0 := by
        rw [e.proportional hr i hj,hi,zero_mul]
      rw [sum_eq_zero (fun j hj => if_neg (not_not.mpr (h0 j hj)))]
      exact dvd_zero _
    · have h1 (j : Fin m) (hj : j ∈ e.block i) : r j ≠ 0 := by
        rw [e.proportional hr i hj]
        exact mul_ne_zero hi (mem_active.mp hj)
      rw [sum_congr rfl (g := fun _ => 1) (fun j hj => if_pos (h1 j hj))]
      simp [(e.block_info i).1]
  have hl := card_le_card (sdiff_subset_sdiff (subset_univ (active r)) (Subset.refl e.full))
  have hh := card_sdiff_add_card_inter (active r) e.full
  have := e.off_small
  have h0 : (active r \ e.full).card = 0 := by omega
  exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h0)

theorem compress_weight {r : V (Fin m)} (hr : r ∈ short w) :
    weight r = 5 * weight (fun i => r (e.pivot i)) := by
  have he : (∑ j ∈ e.full, (r j).natAbs) = weight r := by
    refine sum_subset (subset_univ _) ?_
    intro i _ hi
    have hn := mt (fun h : i ∈ active r => e.within hr h) hi
    simp only [mem_active,not_not] at hn
    simp [hn]
  rw [← he,full,sum_biUnion e.disjoint,weight,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_congr rfl (g := fun _ => (r (e.pivot i)).natAbs) (fun j hj => e.block_abs hr i hj)]
  simp [(e.block_info i).1]

theorem extend {r : V (Fin m)} (hr : r ∈ short w) :
    r = ∑ i, r (e.pivot i) • e.basis i := by
  ext j
  rw [Finset.sum_apply]
  by_cases hj : j ∈ e.full
  · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hj
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · exact e.proportional hr i hi |>.trans (by simp)
    · intro l _ hl
      have hn : j ∉ e.block l := fun h => Finset.disjoint_left.mp
        (e.disjoint (mem_univ l) (mem_univ i) hl) h hi
      have hz : e.basis l j = 0 := by simpa [block] using hn
      simp [hz]
  · have hz : r j = 0 := by simpa using mt (fun h : j ∈ active r => e.within hr h) hj
    rw [hz]
    symm
    apply sum_eq_zero
    intro i _
    have hn : j ∉ e.block i := fun h => hj (mem_biUnion.mpr ⟨i,mem_univ i,h⟩)
    have he : e.basis i j = 0 := by simpa [block] using hn
    simp [he]

end Family

end A60.Pentads
end

noncomputable section
namespace A60.Pentads
open Words Words.Table Finset EvenCase Multiplier Bands
variable {m N b k t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

/-- Ordered signs of a finite basis, as vectors of weight one. -/
def signed (t : ℕ) : Finset (V (Fin t)) :=
  univ.image unit ∪ univ.image (fun i => -unit i)

@[simp] theorem mem_signed (v : V (Fin t)) : v ∈ signed t ↔ weight v = 1 := by
  rw [signed,mem_union,mem_image,mem_image]
  constructor
  · rintro (⟨i,_,rfl⟩ | ⟨i,_,rfl⟩) <;> simp
  · intro hv
    have ha : active v ≠ ∅ := by
      intro h
      have := active_weight v
      simp [hv,h] at this
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ha
    have hn := mem_active.mp hi
    have he : (∑ j ∈ univ.erase i, (v j).natAbs) + (v i).natAbs = 1 :=
      (sum_erase_add _ _ (mem_univ i)).trans hv
    have hz : ∑ j ∈ univ.erase i, (v j).natAbs = 0 := by omega
    have hh (j) (hj : j ≠ i) : v j = 0 := by
      have he' := (sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (v j).natAbs)).mp hz j
        (mem_erase.mpr ⟨hj,mem_univ j⟩)
      omega
    rcases (show v i = 1 ∨ v i = -1 by omega) with h|h
    · left;refine ⟨i,mem_univ i,?_⟩
      ext j
      by_cases hj : j = i
      · simp [unit,hj,h]
      · simp [unit,hj,hh j hj]
    · right;refine ⟨i,mem_univ i,?_⟩
      ext j
      by_cases hj : j = i
      · simp [unit,hj,h]
      · simp [unit,hj,hh j hj]

theorem signed_split {α : Type} [AddCommMonoid α] (f : V (Fin t) → α) :
    (∑ v ∈ signed t, f v) = ∑ i, (f (unit i)+f (-unit i)) := by
  have hd : Disjoint (univ.image unit : Finset (V (Fin t)))
      (univ.image (fun i => -unit i)) := by
    apply Finset.disjoint_left.mpr
    intro v hv hh
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    obtain ⟨j,_,he⟩ := mem_image.mp hh
    have := congrArg charge he
    simp at this
  have hi : Function.Injective (fun i : Fin t => -unit i) :=
    fun _ _ h => unit_injective (neg_injective h)
  rw [signed,sum_union hd,sum_image unit_injective.injOn,sum_image hi.injOn,sum_add_distrib]

theorem signed_size (t : ℕ) : (signed t).card = 2*t := by
  simpa [mul_comm] using signed_split (t := t) (fun _ => (1:ℕ))

theorem signed_weight {R : Finset (V (Fin m))} {p : ℕ}
    (h : ∀ r ∈ R, weight r = p) : (∑ i, ∑ r ∈ R, (r i).natAbs) = R.card*p := by
  rw [sum_comm]
  change (∑ r ∈ R, weight r) = _
  rw [sum_congr rfl h]
  simp

end A60.Pentads
end

noncomputable section
namespace A60.Pentads
open Words Words.Table Finset EvenCase Multiplier Bands
variable {m N b k t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

/-- At most two signs on two distinct positions. -/
theorem two_size {R : Finset (V (Fin t))} (hw : ∀ r ∈ R, weight r = 2)
    (hu : ∀ r ∈ R, ∀ i, (r i).natAbs ≤ 1) : R.card ≤ 2*t*(t-1) := by
  have he (i : Fin t) : (∑ r ∈ R, (r i).natAbs) ≤ 4*(t-1) := by
    let B := R.filter fun v => v i ≠ 0
    have h1 (v) (hv : v ∈ B) : (v i).natAbs = 1 := by
      obtain ⟨hv,hi⟩ := mem_filter.mp hv
      have := hu _ hv i
      omega
    have hs : (∑ v ∈ R, (v i).natAbs) = B.card := by
      have h : (∑ v ∈ B, (v i).natAbs) = ∑ v ∈ R, (v i).natAbs := by
        apply sum_subset (filter_subset _ _)
        intro v hv hv'
        have : v i = 0 := by simpa [B,hv] using hv'
        simp [this]
      rw [← h,sum_congr rfl h1];simp
    let del (v : V (Fin t)) := Function.update v i (0:ℤ)
    let C := (signed t).filter fun v => v i = 0
    have hc : C.card = 2*(t-1) := by
      have hfirst := signed_split (t := t) (fun v => if v i = 0 then (1:ℕ) else 0)
      rw [← sum_filter] at hfirst
      have eq (j : Fin t) : (if unit j i = 0 then (1:ℕ) else 0) +
          (if (-unit j) i = 0 then (1:ℕ) else 0) = if j ≠ i then 2 else 0 := by
        by_cases h : j = i
        · simp [h,unit]
        · simp [h,Ne.symm h,unit]
      rw [sum_congr rfl (fun j _ => eq j),← sum_filter,
        show univ.filter (fun j => j ≠ i) = univ.erase i by ext; simp] at hfirst
      simpa [C,card_erase_of_mem (mem_univ i),mul_comm] using hfirst
    let D := ({-1,1} : Finset ℤ) ×ˢ C
    have hm : Set.MapsTo (fun v => (v i,del v)) (↑B : Set (V (Fin t))) D := by
      intro v hv
      have hh := h1 _ hv
      have hv' := hw v (mem_filter.mp hv).1
      simp only [D,mem_coe,mem_product,mem_insert,mem_singleton,C,mem_filter,mem_signed]
      refine ⟨by omega,?_,by simp [del]⟩
      have he := sum_erase_add univ (fun j => (v j).natAbs) (mem_univ i)
      rw [weight,← sum_erase_add _ _ (mem_univ i),sum_congr rfl
        (g := fun j => (v j).natAbs) (by
          intro j hj; simp [del,(mem_erase.mp hj).1])]
      change (∑ j ∈ univ.erase i, (v j).natAbs) + (v i).natAbs = weight v at he
      rw [show del v i = 0 by simp [del],Int.natAbs_zero]
      omega
    have hin : Set.InjOn (fun v => (v i,del v)) (↑B : Set (V (Fin t))) := by
      intro v _ u _ h
      obtain ⟨ha,hb⟩ := Prod.mk.inj h
      ext j
      by_cases hj : j = i
      · exact hj.symm ▸ ha
      simpa [del,hj] using congrFun hb j
    rw [hs]
    refine (card_le_card_of_injOn _ hm hin).trans ?_
    unfold D
    rw [card_product,hc,show ({-1,1} : Finset ℤ).card = 2 by decide]
    omega
  have hh := sum_le_sum (s := univ) (fun i _ => he i)
  rw [signed_weight hw,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hh
  nlinarith

end A60.Pentads
end

noncomputable section
namespace A60.Pentads
open Words Words.Table Finset EvenCase Multiplier Bands
variable {m N b k t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

def light (w : Fin m → Tone N S) := (short w).filter (fun r => weight r = 5)
def heavy (w : Fin m → Tone N S) := (short w).filter (fun r => weight r = 10)
def ones (w : Fin m → Tone N S) := (heavy w).filter (fun r => ∀ i, (r i).natAbs ≤ 1)
def twos (w : Fin m → Tone N S) := (heavy w).filter (fun r => ¬∀ i, (r i).natAbs ≤ 1)

namespace Family
variable (e : Family w t)

def read (v : V (Fin m)) : V (Fin t) := fun i => v (e.pivot i)
def put (r : V (Fin t)) : V (Fin m) := ∑ i, r i • e.basis i

@[simp] theorem read_put (r : V (Fin t)) : e.read (e.put r) = r := by
  ext i
  simp [read,put,Finset.sum_apply,e.entry]

theorem read_inj : Set.InjOn e.read (short w) := by
  intro r hr v hv he
  have er : r = e.put (e.read r) := e.extend hr
  have ev : v = e.put (e.read v) := e.extend hv
  exact er.trans ((congrArg e.put he).trans ev.symm)

@[simp] theorem put_unit (i : Fin t) : e.put (unit i) = e.basis i := by
  simp [put,unit,ite_smul]

@[simp] theorem put_neg (r : V (Fin t)) : e.put (-r) = -e.put r := by
  simp [put,sum_neg_distrib]

theorem light_sum (f : V (Fin m) → ℚ) :
    (∑ r ∈ light w, f r) = ∑ i, (f (e.basis i)+f (-e.basis i)) := by
  have he : light w = (signed t).image e.put := by
    ext r
    rw [light,mem_filter,mem_image]
    constructor
    · rintro ⟨hr,hw⟩
      refine ⟨e.read r,(mem_signed _).mpr ?_,(e.extend hr).symm⟩
      change weight (fun i => r (e.pivot i)) = 1
      rw [e.compress_weight hr] at hw
      omega
    · rintro ⟨u,hu,rfl⟩
      rw [signed,mem_union] at hu
      rcases hu with hu|hu <;> obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      · rw [put_unit];exact ⟨e.line_in i,e.wt i⟩
      · rw [put_neg,put_unit,neg_short,weight_neg];exact ⟨e.line_in i,e.wt i⟩
  have hin : Function.Injective e.put := Function.LeftInverse.injective e.read_put
  rw [he,sum_image hin.injOn,signed_split]
  simp only [put_unit,put_neg]

include e in
theorem ones_count : (ones w).card ≤ 2*t*(t-1) := by
  have hsub : ones w ⊆ short w := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  rw [← card_image_of_injOn (e.read_inj.mono hsub)]
  apply two_size
  · intro v hv
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hv
    have hh := (mem_filter.mp (mem_filter.mp hr).1).2
    rw [e.compress_weight (hsub hr)] at hh
    unfold read
    omega
  · intro v hv i
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp hr).2 (e.pivot i)

end Family

end A60.Pentads
end

noncomputable section
namespace A60.Pentads
open Words Words.Table Finset EvenCase Multiplier Bands
variable {m N b k t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

namespace Family
variable (e : Family w t)

theorem twice_at {v : V (Fin t)} (hv : weight v = 2) {i : Fin t} (hi : 2 ≤ (v i).natAbs) :
    ∃ u ∈ signed t, v = u+u := by
  have he : (∑ j ∈ univ.erase i, (v j).natAbs) + (v i).natAbs = 2 :=
    (sum_erase_add _ _ (mem_univ i)).trans hv
  have hz : ∑ j ∈ univ.erase i, (v j).natAbs = 0 := by omega
  have hh (j) (hj : j ≠ i) : v j = 0 := by
    have := (sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (v j).natAbs)).mp hz j
      (mem_erase.mpr ⟨hj,mem_univ j⟩)
    omega
  rcases (show v i = 2 ∨ v i = -2 by omega) with h|h
  · refine ⟨unit i,by simp,?_⟩
    ext j
    by_cases hj : j = i
    · simp [hj,h,unit]
    · simp [hj,hh j hj,unit]
  · refine ⟨-unit i,by simp,?_⟩
    ext j
    by_cases hj : j = i
    · simp [hj,h,unit]
    · simp [hj,hh j hj,unit]

theorem doubled {r : V (Fin m)} (hr : r ∈ twos w) :
    ∃ u ∈ signed t, r = e.put u + e.put u := by
  obtain ⟨hh,hu⟩ := mem_filter.mp hr
  obtain ⟨hs,hw⟩ := mem_filter.mp hh
  push Not at hu
  obtain ⟨j,hj⟩ := hu
  have hmem : j ∈ e.full := e.within hs (mem_active.mpr (by omega))
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hmem
  rw [e.block_abs hs i hi] at hj
  rw [e.compress_weight hs] at hw
  have h2 : weight (e.read r) = 2 := by unfold read;omega
  obtain ⟨u,hu,he⟩ := twice_at h2 (i := i) hj
  refine ⟨u,hu,?_⟩
  calc
    r = e.put (e.read r) := e.extend hs
    _ = _ := by rw [he];simp [put,add_smul,sum_add_distrib]

include e in
theorem twos_count : (twos w).card ≤ 2*t := by
  have he : twos w ⊆ (signed t).image (fun u => e.put u + e.put u) := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := e.doubled hv
    exact mem_image.mpr ⟨u,hu,rfl⟩
  exact (card_le_card he).trans (card_image_le.trans_eq (signed_size _))

include e in
theorem twos_shape {r : V (Fin m)} (hr : r ∈ twos w) :
    shape r = M [2,2,2,2,2] ∧ ∀ i, r i = 0 ∨ r i = 2 ∨ r i = -2 := by
  obtain ⟨v,hv,rfl⟩ := e.doubled hr
  have h : weight (e.put v) = 5 ∧ ∀ i, (e.put v i).natAbs ≤ 1 := by
    rw [signed,mem_union] at hv
    rcases hv with hv|hv <;> obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    · rw [put_unit];exact ⟨e.wt i,(e.block_info i).2⟩
    · rw [put_neg,put_unit,weight_neg]
      simpa using And.intro (e.wt i) (e.block_info i).2
  constructor
  · trans weight (e.put v) • ({2}:Shape)
    · rw [shape,weight,sum_smul]
      apply sum_congr rfl
      intro i _
      rw [Pi.add_apply]
      have := h.2 i
      rcases (show e.put v i = 0 ∨ e.put v i = 1 ∨ e.put v i = -1 by omega)
        with he|he|he <;> rw [he] <;> decide +kernel
    · rw [h.1];decide +kernel
  · intro i
    rw [Pi.add_apply]
    have := h.2 i
    omega

end Family

end A60.Pentads
end
