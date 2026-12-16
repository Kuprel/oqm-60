import A60.Reflection

/-! Odd short relations with a nonzero coefficient at the origin. -/

noncomputable section
namespace A60.Census
open Finset Grid Polynomial

variable {n p m k i j : ℕ} {z : ℂ} {a b : Row} {sym : Bool}

structure Point (n : ℕ) (z : ℂ) (a : Row) : Prop where
  eqn : vanishes n z a
  origin : a 0 ≠ 0
  odd : Odd (weight n a)
  bound : weight n a ≤ 11
  sharp : 11 ∣ n → weight n a ≤ 10

structure Pinned (n : ℕ) (z : ℂ) : Prop where
  shape : ∀ a, Point n z a → weight n a = 5 ∨ weight n a = 7
  fixed : ∀ a, Point n z a → ∀ b, Point n z b → weight n a = weight n b →
    a 0 = b 0 → readRow n a = readRow n b

theorem Point.pos (h : Point n z a) : 0 < weight n a := by
  have := h.odd
  rcases this with ⟨r,hr⟩
  omega

theorem Pinned.units (h : Pinned n z) (ho : Fits (ordinary n z) (plain n))
    (ha : Point n z a) : Small n a := by
  apply ho.units a ha.eqn
  change weight n a < 10
  have := h.shape _ ha
  omega

theorem pinned_prime (hp : p = 5 ∨ p = 7) (hz : IsPrimitiveRoot z p) : Pinned p z := by
  have he (a) (ha : Point p z a) : ∀ i, i < p → a i = a 0 := by
    have hh : aeval z (row p a) = aeval z (row p (fun _ => 0)) := by
      rw [show aeval z (row p a) = 0 from ha.eqn]
      simp [row_value]
    simpa using (prime_row_iff (by rcases hp with rfl|rfl <;> decide) hz _ _).mp hh
  constructor
  · intro a ha
    have hw : weight p a = p*(a 0).natAbs := by
      rw [weight,sum_congr rfl (g:=fun _ => (a 0).natAbs)
        (fun i hi => congrArg Int.natAbs (he a ha _ (mem_range.mp hi)))]
      simp
    have := ha.bound
    obtain ⟨t,ht⟩ := ha.odd
    rcases hp with rfl|rfl <;> omega
  · intro a ha b hb _ h
    exact read_eq.mpr fun i hi => (he _ ha i hi).trans (h.trans (he _ hb i hi).symm)

theorem drop_side {p : ℕ} (hp : 0 < p) (w : ℕ → ℕ)
    (hw : (∑ i ∈ range p, w i) ≤ 11)
    (ho : Odd (∑ i ∈ range p, w i)) (h0 : w 0 ≠ 0)
    (hs : ∀ i, i < p → w i = 0 ∨ w i = 5 ∨ 7 ≤ w i) :
    ∀ i, i < p → i ≠ 0 → w i = 0 := by
  have hlo := (hs 0 hp).resolve_left h0
  have he := sum_erase_add (range p) w (mem_range.mpr hp)
  let s := (range p).erase 0
  have hl : (∑ i ∈ s, w i) ≤ 6 := by unfold s;omega
  have ht : 5 ∣ ∑ i ∈ s, w i := by
    apply dvd_sum
    intro i hi
    have h₁ := (single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) hi).trans hl
    have h₂ := hs i (mem_range.mp (mem_erase.mp hi).2)
    omega
  have hz : (∑ i ∈ s, w i) = 0 := by
    obtain ⟨r,hr⟩ := ho
    change (∑ i ∈ s, w i) + w 0 = _ at he
    omega
  intro i hi hn
  exact (sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (w i))).mp hz i
    (mem_erase.mpr ⟨hn,mem_range.mpr hi⟩)

end A60.Census
end

noncomputable section
namespace A60.Census
open Finset Grid Polynomial

variable {n p m k i j : ℕ} {z : ℂ} {a b : Row} {sym : Bool}

theorem odd_shift (s : ℤ) (hs : s = 1 ∨ s = -1) (t : ℕ → ℤ)
    (hw : (∑ i ∈ range 7, ((s+t i).natAbs + 4*(t i).natAbs)) ≤ 11)
    (ho : Odd (∑ i ∈ range 7, ((s+t i).natAbs + 4*(t i).natAbs))) :
    ∀ i, i < 7 → t i = 0 := by
  let w (i : ℕ) := (s+t i).natAbs + 4*(t i).natAbs
  have hl (i) : 1 ≤ w i := by unfold w;omega
  have he : (∑ i ∈ range 7, (w i - 1)) + 7 = ∑ i ∈ range 7, w i := by
    have h := sum_add_distrib (s:=range 7) (f:=fun i => w i - 1) (g:=fun _ => 1)
    simp only [Nat.sub_add_cancel (hl _),sum_const,card_range,smul_eq_mul,mul_one] at h
    exact h.symm
  change (∑ i ∈ range 7, w i) ≤ 11 at hw
  change Odd (∑ i ∈ range 7, w i) at ho
  have hh (i) (hi : i ∈ range 7) : w i = 1 ∨ w i = 4 := by
    have ht := single_le_sum (f:=fun i => w i-1) (fun _ _ => Nat.zero_le _) hi
    have hu : w i ≤ 5 := by omega
    unfold w at hu ⊢
    omega
  have hd : 3 ∣ ∑ i ∈ range 7, (w i - 1) := by
    apply dvd_sum
    intro i hi
    have := hh i hi
    omega
  obtain ⟨r,hr⟩ := ho
  intro i hi
  have ht := single_le_sum (f:=fun i => w i-1) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
  have hu : w i ≤ 1 := by omega
  unfold w at hu
  omega

theorem point35_cases (hz : IsPrimitiveRoot z 35) (ha : Point 35 z a) : Pass5 a ∨ Line7 a := by
  let b := slices 7 5 5 a
  have hw := ha.bound
  have ho := ha.odd
  rw [weight_slices (p:=7) (m:=5) (k:=5) (by decide) (by decide) (by decide)] at hw ho
  change (∑ i ∈ range 7, weight 5 (b i)) ≤ 11 at hw
  change Odd (∑ i ∈ range 7, weight 5 (b i)) at ho
  have he : gridEval 7 5 z b = 0 :=
    (eval_slices (p:=7) (m:=5) (k:=5) (by decide) (by decide) (by decide) hz a).symm.trans ha.eqn
  have hg := (grid_iff (p:=7) (m:=5) (by decide) (by decide) (by decide) hz b).mp he
  obtain ⟨u,hu,hwu⟩ := sparse_row (p:=7) (fun i => weight 5 (b i)) 2 (by omega)
  have hd (i) (hi : i < 7) (j) (hj : j < 5) : b i j = b u j + (b i 0 - b u 0) := by
    have h₁ := hg u hu j hj
    have h₂ := hg i hi j hj
    omega
  by_cases h : weight 5 (b u) = 0
  · left
    intro i hi j hj
    change b i j = b i 0
    rw [hd i hi j hj,zero_entry h j hj,zero_entry h 0 (by decide)]
    simp
  obtain ⟨j,hj,s,hs,he'⟩ := unit_at (b u) (n:=5) (by omega)
  let t (i : ℕ) := b i 0 - b u 0
  have hv (i) (hi : i < 7) (k) (hk : k < 5) :
      b i k = (if k = j then s else 0) + t i := by
    rw [hd i hi k hk,he' k hk]
  have hh := sum_congr (s₁:=range 7) rfl
    (fun i hi => shifted_weight (b i) hj s (t i) (hv i (mem_range.mp hi)))
  rw [hh] at hw ho
  refine Or.inr ⟨j,hj,s,(signs_mem s).mpr hs,?_⟩
  intro i hi k hk
  exact (hv i hi k hk).trans (by rw [odd_shift s hs t hw ho i hi,add_zero])

end A60.Census
end

noncomputable section
namespace A60.Census
open Finset Grid Polynomial

variable {n p m k i j : ℕ} {z : ℂ} {a b : Row} {sym : Bool}

theorem point35_descr (hz : IsPrimitiveRoot z 35) (ha : Point 35 z a) :
    (weight 35 a = 5 ∨ weight 35 a = 7) ∧
    ∀ i, i < 7 → ∀ j, j < 5 → slices 7 5 5 a i j =
      if (if weight 35 a = 5 then i else j) = 0 then a 0 else 0 := by
  have he : slices 7 5 5 a 0 0 = a 0 := by simp [slices,posAt]
  have hn : slices 7 5 5 a 0 0 ≠ 0 := by rw [he];exact ha.origin
  rcases point35_cases hz ha with h|h
  · have hh : weight 35 a = 5 := by
      have := pass_weight h
      have := ha.bound
      obtain ⟨t,ht⟩ := ha.odd
      omega
    refine ⟨Or.inl hh,?_⟩
    intro i hi j hj
    rw [hh,if_pos rfl,h i hi j hj]
    split
    · subst i;exact he
    rename_i hi'
    let w (i) := weight 5 (slices 7 5 5 a i)
    have hw (r) (hr : r < 7) : w r = 5*(slices 7 5 5 a r 0).natAbs := by
      unfold w
      rw [weight,sum_congr rfl (g:=fun _ => (slices 7 5 5 a r 0).natAbs)
        (fun j hj => congrArg Int.natAbs (h r hr _ (mem_range.mp hj)))]
      simp
    have hw' : ∑ i ∈ range 7, w i = 5 :=
      (weight_slices (p:=7) (m:=5) (k:=5) (by decide) (by decide) (by decide) a).symm.trans hh
    have ht := sum_erase_add (range 7) w (mem_range.mpr (by decide : 0 < 7))
    have hu := single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) (mem_erase.mpr
      ⟨hi',mem_range.mpr hi⟩)
    rw [hw i hi] at hu
    rw [hw 0 (by decide)] at ht
    omega
  · have hh := (line_stats h).1
    obtain ⟨j,hj,s,_,hs⟩ := h
    have hx := hs 0 (by decide) 0 (by decide)
    have hj' : j = 0 := by split at hx <;> omega
    subst j
    rw [he,if_pos rfl] at hx
    subst s
    refine ⟨Or.inr hh,?_⟩
    intro i hi j hj
    rw [hh,if_neg (by decide : (7:ℕ) ≠ 5)]
    exact hs i hi j hj

theorem pinned35 (hz : IsPrimitiveRoot z 35) : Pinned 35 z := by
  refine ⟨fun _ ha => (point35_descr hz ha).1,?_⟩
  intro a ha b hb hw h
  apply read_slices (p:=7) (m:=5) (k:=5) (by decide) (by decide) (by decide)
  intro i hi
  apply read_eq.mpr
  intro j hj
  rw [(point35_descr hz ha).2 i hi j hj,(point35_descr hz hb).2 i hi j hj,hw,h]

end A60.Census
end

noncomputable section
namespace A60.Census
open Finset Grid Polynomial

variable {n p m k i j : ℕ} {z : ℂ} {a b : Row} {sym : Bool}

theorem Point.reduce (d : Cut p m k) (o : Fits (ordinary m (z^p)) (plain m))
    (ha : Point (p*m) z a) (hs : Splits p m k z a) :
    Point m (z^p) (slices p m k a 0) ∧ weight (p*m) a = weight m (slices p m k a 0) ∧
    ∀ i, i < p → i ≠ 0 → weight m (slices p m k a i) = 0 := by
  let w (i) := weight m (slices p m k a i)
  have he : weight (p*m) a = ∑ i ∈ range p, w i := weight_slices d.prime.pos d.pos d.cop a
  have hn : slices p m k a 0 0 ≠ 0 := by rw [at_center d.prime.pos d.pos,mul_zero];exact ha.origin
  have hz : w 0 ≠ 0 := fun h => hn (zero_entry h 0 d.pos)
  have ht := ha.odd
  rw [he] at ht
  have hw (i) (hi : i < p) : w i = 0 ∨ w i = 5 ∨ 7 ≤ w i := by
    by_cases hh : w i ≤ 10
    · exact o.gap _ (hs i hi) hh
    · omega
  have hside := drop_side d.prime.pos w (he.symm.trans_le ha.bound) ht hz hw
  have hh : weight (p*m) a = weight m (slices p m k a 0) := he.trans
    (sum_eq_single_of_mem 0 (mem_range.mpr d.prime.pos) fun i hi hn => hside i (mem_range.mp hi) hn)
  refine ⟨⟨hs 0 d.prime.pos,hn,hh ▸ ha.odd,hh.symm.trans_le ha.bound,?_⟩,hh,hside⟩
  intro h
  exact hh.symm.trans_le (ha.sharp (dvd_mul_of_dvd_right h p))

theorem Pinned.lift (d : Cut p m k) (o : Fits (ordinary m (z^p)) (plain m))
    (h : Pinned m (z^p)) (hs : ∀ a, Point (p*m) z a → Splits p m k z a) :
    Pinned (p*m) z := by
  constructor
  · intro a ha
    obtain ⟨hc,hw,_⟩ := ha.reduce d o (hs _ ha)
    rw [hw]
    exact h.shape _ hc
  · intro a ha b hb hw he
    obtain ⟨hu,h₁,hx⟩ := ha.reduce d o (hs _ ha)
    obtain ⟨hv,h₂,hy⟩ := hb.reduce d o (hs _ hb)
    apply read_slices d.prime.pos d.pos d.cop
    intro i hi
    by_cases hi' : i = 0
    · subst i
      apply h.fixed _ hu _ hv (h₁.symm.trans (hw.trans h₂))
      rw [at_center d.prime.pos d.pos,at_center d.prime.pos d.pos,mul_zero,he]
    exact zeros (hx i hi hi') (hy i hi hi')

theorem Pinned.step (hp : p.Prime) (ho : Odd p) (hm : 0 < m) (hmo : Odd m)
    (hh : 11 ≤ p ∨ p ∣ m) (hz : IsPrimitiveRoot z (p*m))
    (o : Fits (ordinary m (z^p)) (plain m)) (h : Pinned m (z^p)) : Pinned (p*m) z := by
  by_cases hd : p ∣ m
  · exact h.lift (k:=1) ⟨hp,ho,hm,hmo,Nat.coprime_one_right p,Or.inr rfl⟩ o
      (fun _ ha => repeated_eval hp hm hd hz _ ha.eqn)
  have hc := hp.coprime_iff_not_dvd.mpr hd
  apply h.lift (k:=m) ⟨hp,ho,hm,hmo,hc,Or.inl rfl⟩ o
  intro a ha
  have he := ha.eqn
  rw [vanishes,eval_slices hp.pos hm hc hz,slice_iff hp hm hc hz] at he
  have hw : weight (p*m) a < p := by
    have := hh.resolve_right hd
    by_cases hv : p = 11
    · subst p;exact Nat.lt_succ_of_le (ha.sharp (dvd_mul_right 11 m))
    have := ha.bound
    omega
  rw [weight_slices hp.pos hm hc] at hw
  obtain ⟨j,hj,hwj⟩ := sparse_row (p:=p) (fun i => weight m (slices p m m a i)) 1 (by omega)
  intro i hi
  rw [vanishes,he i hi,← he j hj,weight_zero _ (by omega),map_zero]

end A60.Census
end

noncomputable section
namespace A60.Census
open Finset Grid Polynomial

variable {n p m k i j : ℕ} {z : ℂ} {a b : Row} {sym : Bool}

theorem pinned_odd (hn : 0 < n) (h2 : ¬2 ∣ n) (h3 : ¬3 ∣ n) (hz : IsPrimitiveRoot z n) :
    Pinned n z := by
  induction n using Nat.strong_induction_on generalizing z with
  | h n ih =>
    rcases cases_odd hn h2 h3 with (rfl|rfl|rfl|rfl)|⟨p,hp,hd,h⟩
    · have hh (a : Row) (ha : Point 1 z a) : False := by
        have h : a 0 = 0 := by simpa [vanishes,row_value] using ha.eqn
        exact ha.origin h
      exact ⟨fun _ ha => (hh _ ha).elim,fun _ ha => (hh _ ha).elim⟩
    · exact pinned_prime (Or.inl rfl) hz
    · exact pinned_prime (Or.inr rfl) hz
    · exact pinned35 hz
    have hm := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
    have he := Nat.mul_div_cancel' hd
    have hz' : IsPrimitiveRoot z (p*(n/p)) := by rwa [he]
    have hr : IsPrimitiveRoot (z^p) (n/p) := hz'.pow (Nat.mul_pos hp.pos hm) rfl
    have h₂ : ¬2 ∣ n/p := fun h => h2 (dvd_trans h (Nat.div_dvd_of_dvd hd))
    have h₃ : ¬3 ∣ n/p := fun h => h3 (dvd_trans h (Nat.div_dvd_of_dvd hd))
    have ho : Odd p := Nat.odd_iff.mpr (by have : ¬2 ∣ p := fun h => h2 (dvd_trans h hd);omega)
    have hi := ih (n/p) (Nat.div_lt_self hn hp.one_lt) hm h₂ h₃ hr
    have hh := hi.step hp ho hm (Nat.odd_iff.mpr (by omega)) h hz' (ordinary_odd hm h₂ h₃ hr)
    rwa [he] at hh

end A60.Census
end
