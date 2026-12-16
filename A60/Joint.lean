import A60.Fives

/-! Joint coordinate counts for the signed even bands. -/

noncomputable section
namespace A60.Grid
open Polynomial Finset
variable {p m k : ℕ} {z : ℂ}

/-- A statistic of two rows that ignores a simultaneous sign change. -/
structure Statistic (f : ℤ → ℤ → ℤ) : Prop where
  zero : f 0 0 = 0
  flip : ∀ a b, f (-a) (-b) = f a b

def Joint (p n : ℕ) : Prop :=
  ∀ {z : ℂ}, IsPrimitiveRoot z (2*n) → ∀ a b, weight n a ≤ 20 → weight n b ≤ 20 →
    aeval z (row n a) = 0 → aeval z (row n b) = 0 →
    ∀ f, Statistic f → (p:ℤ) ∣ ∑ i ∈ range n, f (a i) (b i)

theorem periodic_dvd {a : ℕ → ℤ} (hp : Periodic p k a) :
    (p:ℤ) ∣ ∑ i ∈ range (p*k), a i := by
  refine ⟨∑ i ∈ range k, a i,?_⟩
  suffices hs : ∀ b : ℕ, b ≤ p → (∑ i ∈ range (b*k), a i) = b*∑ i ∈ range k, a i from hs p le_rfl
  intro b hb
  induction b with
  | zero => simp
  | succ b ih =>
    have hl : (b+1)*k ≤ p*k := Nat.mul_le_mul_right _ hb
    rw [Nat.succ_mul, sum_range_add,ih (by omega),Nat.cast_succ,add_mul,one_mul]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    exact hp (b*k+j) (by rw [Nat.succ_mul] at hl;omega) j
      (by rw [Nat.succ_mul] at hl;omega) (by simp [Nat.ModEq])

def twist (a : ℕ → ℤ) (i : ℕ) := (-1:ℤ)^i * a i

theorem twisted (hl : Lines p k) (ho : Odd (p*k)) (hz : IsPrimitiveRoot z (2*(p*k)))
    (a : ℕ → ℤ) (hw : weight (p*k) a ≤ 20) (he : aeval z (row (p*k) a) = 0) :
    Periodic p k (twist a) := by
  apply hl (neg_primitive ho hz)
  · simpa [weight,twist,Int.natAbs_mul] using hw
  · rw [← he,row_value,row_value]
    apply sum_congr rfl
    intro i _
    simp only [twist,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
    rw [mul_comm ((-1:ℂ)^i),mul_assoc,← mul_pow,neg_mul_neg,one_mul]

theorem joint_odd (hl : Lines p k) (ho : Odd (p*k)) : Joint p (p*k) := by
  intro z hz a b ha hb he he' f hf
  have ht := twisted hl ho hz a ha he
  have hu := twisted hl ho hz b hb he'
  have h (i : ℕ) : f (a i) (b i) = f (twist a i) (twist b i) := by
    rcases Nat.even_or_odd i with hi|hi
    · simp [twist,hi.neg_one_pow]
    · simp [twist,hi.neg_one_pow,hf.flip]
  refine periodic_dvd (a := fun i => f (a i) (b i)) ?_
  intro i hi j hj hij
  dsimp only
  rw [h i, h j, ht i hi j hj hij,hu i hi j hj hij]

end A60.Grid
end

noncomputable section
namespace A60.Grid
open Polynomial Finset
variable {p m k : ℕ} {z : ℂ}

theorem joint_double (hm : 0 < m) (hl : Joint p m) : Joint p (2*m) := by
  intro z hz a b ha hb he he' f hf
  have hsubs (q : ℕ) (_ : q.Prime) (h : q ∣ 2) : q ∣ 2*m := dvd_mul_of_dvd_left h m
  rw [skew_split hm, residue_iff (by decide) (by omega) hsubs hz] at he he'
  rw [weight_slices (by decide) hm (Nat.coprime_one_right 2)] at ha hb
  rw [reindex (by decide) hm (Nat.coprime_one_right 2)]
  apply dvd_sum
  intro i hi
  have hle (c : ℕ → ℤ) := single_le_sum (f := fun j => weight m (slices 2 m 1 c j))
    (fun _ _ => Nat.zero_le _) hi
  exact hl (hz.pow (by omega) rfl) _ _ ((hle a).trans ha) ((hle b).trans hb)
    (he i (mem_range.mp hi)) (he' i (mem_range.mp hi)) f hf

def Apart (p k : ℕ) : Prop :=
  ∀ l, Nat.Prime l → l ∣ k → l = 2 ∨ l = p ∨ 21 ≤ l

theorem joint_rule (hp : Nat.Prime p) (ho : Odd p) (hk : 0 < k) (hf : Apart p k) :
    Joint p (p*k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hd : 2 ∣ k
    · have hn : 0 < k/2 := by omega
      have hh : Joint p (p*(k/2)) := ih (k/2) (by omega) hn
        (fun l hl h => hf l hl (dvd_trans h (Nat.div_dvd_of_dvd hd)))
      have h : Joint p (2*(p*(k/2))) := joint_double (Nat.mul_pos hp.pos hn) hh
      rw [mul_left_comm,Nat.mul_div_cancel' hd] at h
      exact h
    · refine joint_odd (lines_rule hp hk ?_) (ho.mul (Nat.odd_iff.mpr (by omega)))
      intro l hl h
      exact (hf l hl h).resolve_left (by rintro rfl; contradiction)

end A60.Grid
end

noncomputable section
namespace A60.Bands
open Words Finset EvenCase Checks
variable {p m k N : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

def Joint (p : ℕ) (w : Fin m → Tone N S) : Prop :=
  ∀ v u, weight v ≤ 10 → weight u ≤ 10 → freq w v = 0 → freq w u = 0 →
    ∀ f : ℤ → ℤ → ℤ, (∀ y, f 0 y = 0) → (∀ x y, f (-x) (-y) = f x y) →
      (p:ℤ) ∣ ∑ i, f (v i) (u i)

theorem joint_sum {r : ℕ} (h : 2*m ≤ r) (hr : r ≤ k) (v u : V (Fin m))
    (f : ℤ → ℤ → ℤ) (h0 : ∀ y, f 0 y = 0) (hf : ∀ x y, f (-x) (-y) = f x y) :
    (∑ i ∈ range k, f (skew r v i) (skew r u i)) = 2*∑ i, f (v i) (u i) := by
  rw [skew_sum h hr v (fun i a => f a (skew r u i)) (fun i => h0 _),two_mul,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hl : skew r u i.val = u i := dif_pos i.isLt
  have hb : skew r u (r-1-i.val) = -u i := by
    rw [skew,dif_neg (by omega),dif_pos (by omega)]
    congr 2
    ext
    dsimp
    omega
  rw [hl,hb,hf]

theorem band_joint {b : ℕ} (hN : N%2 = 1) (hb : b ≤ 1) (hn : N+1 = 2*k)
    (ho : _root_.Odd p) (hl : Grid.Joint p k) : Joint p (evenList N b hN hb) := by
  intro v u hv hu hz hz' f h0 hf
  have hk : (N+1)/2 = k := by omega
  have hc : 2*count N b ≤ k-b := by unfold count;omega
  have hr : IsPrimitiveRoot (zeta N ^ 2) (2*k) := (primitive_zeta N).pow (by omega) (by omega)
  have eq (x) (hx : freq (evenList N b hN hb) x = 0) :
      Polynomial.aeval (zeta N ^ 2) (Grid.row k (skew (k-b) x)) = 0 := by
    have h := band_eval hN hb x
    rw [hx,Complex.ofReal_zero,eq_comm,mul_eq_zero,hk] at h
    exact h.resolve_left (pow_ne_zero _ ((primitive_zeta N).ne_zero (by omega)))
  have hd := hl hr (skew (k-b) v) (skew (k-b) u)
    (by rw [skew_weight hc (Nat.sub_le _ _)]; omega)
    (by rw [skew_weight hc (Nat.sub_le _ _)]; omega) (eq _ hz) (eq _ hz') f ⟨h0 0,hf⟩
  rw [joint_sum hc (Nat.sub_le _ _) v u f h0 hf] at hd
  obtain ⟨d,hd⟩ := hd
  obtain ⟨a,ha⟩ := ho
  let x := ∑ i, f (v i) (u i)
  change 2*x = (p:ℤ)*d at hd
  refine ⟨x-a*d,?_⟩
  change x = (p:ℤ)*(x-a*d)
  have h : (p:ℤ) = 2*a+1 := by exact_mod_cast ha
  linear_combination -a*hd - x*h

theorem isolated {b : ℕ} (hN : N%2 = 1) (hb : b ≤ 1) (hn : N+1 = 2*(p*k))
    (hp : Nat.Prime p) (ho : _root_.Odd p) (hf : Grid.Apart p k) :
    Joint p (evenList N b hN hb) := by
  have hk : 0 < k := by by_contra! h; rw [show k = 0 by omega,mul_zero,mul_zero] at hn;omega
  exact band_joint hN hb hn ho (Grid.joint_rule hp ho hk hf)

end A60.Bands
end

noncomputable section
namespace A60.Bands
open Words Finset EvenCase Checks
variable {p m k N : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

def active (v : V (Fin m)) : Finset (Fin m) := univ.filter fun i => v i ≠ 0

@[simp] theorem mem_active {i : Fin m} {v : V (Fin m)} : i ∈ active v ↔ v i ≠ 0 := by
  simp [active]

theorem active_pos {r : V (Fin m)} (hr : r ≠ 0) : 0 < (active r).card := by
  rw [card_pos]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hr
  exact ⟨i,mem_active.mpr hi⟩

theorem active_weight (v : V (Fin m)) :
    (∑ i ∈ active v, (v i).natAbs) = weight v := by
  refine sum_subset (subset_univ _) ?_
  intro i _ hi
  simp only [mem_active,not_not] at hi
  simp [hi]

theorem card_active (v : V (Fin m)) : (active v).card ≤ weight v := by
  rw [← active_weight]
  simpa using sum_le_sum (s := active v) (f := fun _ => 1) (g := fun i => (v i).natAbs)
    (fun i hi => by have := mem_active.mp hi;omega)

theorem Joint.support_dvd (h : Joint p w) {v : V (Fin m)} (hw : weight v ≤ 10)
    (hz : freq w v = 0) : p ∣ (active v).card := by
  have hd := h v v hw hw hz hz (fun x _ => if x ≠ 0 then 1 else 0)
    (by simp) (by simp)
  have hh : (∑ i, if v i ≠ 0 then (1:ℤ) else 0) = ((active v).card:ℤ) := by
    rw [← sum_filter]
    simp [active]
  rw [hh] at hd
  exact_mod_cast hd

theorem Joint.support (h : Joint p w) {v : V (Fin m)} (hw : weight v ≤ 10)
    (hz : freq w v = 0) (hv : v ≠ 0) : p ≤ (active v).card :=
  Nat.le_of_dvd (active_pos hv) (h.support_dvd hw hz)

theorem Joint.weight_dvd (h : Joint p w) {v : V (Fin m)} (hw : weight v ≤ 10)
    (hz : freq w v = 0) : p ∣ weight v := by
  have hd := h v v hw hw hz hz (fun x _ => x.natAbs) (by simp) (by simp)
  rw [← Nat.cast_sum] at hd
  exact_mod_cast hd

theorem Joint.four (h : Joint p w) (hp : 5 ≤ p) : FreeFour w 1 := by
  intro v hv _ hz
  by_contra hne
  have := (h.support (by omega) hz hne).trans (card_active v)
  omega

theorem Joint.small (h : Joint p w) (hm : m < p) : Sparse w := by
  intro v hv hz
  by_contra hne
  have := (h.support hv hz hne).trans (card_le_univ (active v))
  rw [Fintype.card_fin] at this
  omega

theorem Joint.units (h : Joint p w) {v : V (Fin m)} (hw : weight v ≤ 10)
    (hz : freq w v = 0) (hp : weight v = p) (hv : v ≠ 0) :
    (active v).card = p ∧ ∀ i, (v i).natAbs ≤ 1 := by
  have he := le_antisymm ((card_active v).trans hp.le) (h.support hw hz hv)
  have hl (i) (hi : i ∈ active v) : 1 ≤ (v i).natAbs := by have := mem_active.mp hi;omega
  have hs : (∑ _i ∈ active v, 1) = ∑ i ∈ active v, (v i).natAbs := by
    rw [active_weight,hp];simp [he]
  refine ⟨he,fun i => ?_⟩
  by_cases hi : v i = 0
  · simp [hi]
  exact ((sum_eq_sum_iff_of_le hl).mp hs i (mem_active.mpr hi)).ge

end A60.Bands
end

noncomputable section
namespace A60.Bands
open Words Finset EvenCase Checks
variable {p m k N : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

open scoped Classical

def short (w : Fin m → Tone N S) : Finset (V (Fin m)) :=
  (Fintype.piFinset (fun _ : Fin m => Icc (-10:ℤ) 10)).filter (fun r => weight r ≤ 10 ∧ freq w r = 0 ∧ r ≠ 0)

@[simp] theorem mem_short {r : V (Fin m)} :
    r ∈ short w ↔ weight r ≤ 10 ∧ freq w r = 0 ∧ r ≠ 0 := by
  rw [short,mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨hw,_⟩
  have h (i) : (r i).natAbs ≤ 10 :=
    (single_le_sum (f := fun j => (r j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hw
  apply Fintype.mem_piFinset.mpr
  intro i
  have := h i
  exact mem_Icc.mpr (by omega)

theorem short_covers (w : Fin m → Tone N S) : Covers w (insert 0 (short w)) false := by
  intro v hv _
  by_cases h : v = 0 <;> simp [h,hv]

@[simp] theorem neg_short {v : V (Fin m)} : -v ∈ short w ↔ v ∈ short w := by simp

theorem Joint.equal (h : Joint p w) {v u : V (Fin m)}
    (hv : v ∈ short w) (hu : u ∈ short w) (hvp : weight v = p) (hup : weight u = p)
    {i : Fin m} (hi : v i ≠ 0) (he : v i = u i) : v = u := by
  obtain ⟨hv,hz,hv'⟩ := mem_short.mp hv
  obtain ⟨hu,hz',hu'⟩ := mem_short.mp hu
  have hd := h v u hv hu hz hz' (fun x y => if x ≠ 0 ∧ x = y then 1 else 0)
    (by simp) (by simp)
  let C := univ.filter (fun j => v j ≠ 0 ∧ v j = u j)
  have hh : (∑ j, if v j ≠ 0 ∧ v j = u j then (1:ℤ) else 0) = (C.card:ℤ) := by
    rw [← sum_filter];simp [C]
  rw [hh] at hd
  have hl := Nat.le_of_dvd (show 0 < C.card from card_pos.mpr
    ⟨i,mem_filter.mpr ⟨mem_univ i,hi,he⟩⟩) (show p ∣ C.card by exact_mod_cast hd)
  have hsub : C ⊆ active v := fun j hj => mem_active.mpr (mem_filter.mp hj).2.1
  have hsub' : C ⊆ active u := by
    intro j hj
    obtain ⟨hn,hju⟩ := (mem_filter.mp hj).2
    exact mem_active.mpr (by rwa [← hju])
  have hvc := eq_of_subset_of_card_le hsub
    ((card_active v).trans (hvp.le.trans hl))
  have huc := eq_of_subset_of_card_le hsub'
    ((card_active u).trans (hup.le.trans hl))
  ext j
  by_cases hj : j ∈ C
  · exact (mem_filter.mp hj).2.2
  · have hzv : v j = 0 := by simpa [hvc] using hj
    have hzu : u j = 0 := by simpa [huc] using hj
    rw [hzv,hzu]

end A60.Bands
end

noncomputable section
namespace A60.Bands
open Words Finset EvenCase Checks
variable {p m k N : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

theorem Joint.tally (h : Joint p w) (R : Finset (V (Fin m))) (hr : R ⊆ short w)
    (hp : ∀ v ∈ R, weight v = p) (i : Fin m) :
    (∑ v ∈ R, (v i).natAbs) ≤ 2 := by
  let B := R.filter fun v => v i ≠ 0
  have hin : Set.InjOn (fun v => v i) (↑B : Set (V (Fin m))) := by
    intro v hv u hu
    obtain ⟨hv,hi⟩ := mem_filter.mp hv
    have hu := (mem_filter.mp hu).1
    exact h.equal (hr hv) (hr hu) (hp v hv) (hp u hu) hi
  have h1 (v) (hv : v ∈ B) : (v i).natAbs = 1 := by
    obtain ⟨hv,hi⟩ := mem_filter.mp hv
    obtain ⟨hw,hz,hv'⟩ := mem_short.mp (hr hv)
    have := (h.units hw hz (hp v hv) hv').2 i
    omega
  have he : (∑ v ∈ R, (v i).natAbs) = ∑ v ∈ B, (v i).natAbs := by
    symm
    apply sum_subset (filter_subset _ _)
    intro v hv hv'
    have : v i = 0 := by simpa [B,hv] using hv'
    simp [this]
  have hsub : B.image (fun v => v i) ⊆ ({-1,1} : Finset ℤ) := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    have := h1 v hv
    simp only [mem_insert,mem_singleton]
    omega
  rw [he,sum_congr rfl h1,sum_const,smul_eq_mul,mul_one,← card_image_of_injOn hin]
  exact (card_le_card hsub).trans (by decide)

theorem Joint.count (h : Joint p w) (R : Finset (V (Fin m))) (hr : R ⊆ short w)
    (hp : ∀ v ∈ R, weight v = p) : R.card * p ≤ m*2 := by
  have hc := sum_le_sum (s := univ) (fun i _ => h.tally R hr hp i)
  rw [sum_comm] at hc
  change ∑ v ∈ R, weight v ≤ _ at hc
  rw [sum_congr rfl hp] at hc
  simpa using hc

theorem Joint.seven {w : Fin m → Tone N S} (h : Joint 7 w) (v : V (Fin m)) (hv : v ∈ short w) :
    weight v = 7 := by
  obtain ⟨hw,hz,hv⟩ := mem_short.mp hv
  have := h.weight_dvd hw hz
  have := mt weight_eq_zero.mp hv
  omega

theorem Joint.seven_count (h : Joint 7 w) : (short w).card * 7 ≤ m*2 :=
  h.count _ (Subset.refl _) h.seven

end A60.Bands
end
