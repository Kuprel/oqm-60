import A60.Deviation

/-! Geometry of the exceptional row in a vanishing cyclotomic sum. -/

noncomputable section
namespace A60.Grid
open Polynomial Finset
variable {p m k : ℕ} {z : ℂ}

variable {l : ℕ}

/-- A signed translate of a complete coset of the order-l subgroup. The
    shift is an arbitrary representative. -/
def stripe (q l d : ℕ) (s : ℤ) (x : ℕ) : ℤ := if x ≡ d [MOD q/l] then s else 0

def Stripe (q l : ℕ) (a : ℕ → ℤ) : Prop :=
  ∃ d s, (s = 1 ∨ s = -1) ∧ SameRow q a (stripe q l d s)

def Stripes (q : ℕ) : Prop :=
  ∀ {z : ℂ}, IsPrimitiveRoot z q → ∀ a, weight q a ≤ 20 →
    aeval z (row q a) = 0 → weight q a ≠ 0 → Stripe q (weight q a) a

theorem index_cover (hp : 0 < p) (hm : 0 < m) (hc : p.Coprime k)
    {x : ℕ} (hx : x < p*m) : ∃ i j, i < p ∧ j < m ∧ posAt p m k i j = x := by
  have hx' := mem_range.mpr hx
  rw [← index_image hp hm hc] at hx'
  obtain ⟨⟨b,c⟩,h,rfl⟩ := mem_image.mp hx'
  exact ⟨b,c,mem_range.mp (mem_product.mp h).1,mem_range.mp (mem_product.mp h).2,rfl⟩

theorem stripe_slice (hp : 0 < p) (hc : p.Coprime k) (hd : l ∣ m)
    {u i : ℕ} (hu : u < p) (hi : i < p) (d j : ℕ) (s : ℤ) :
    slices p m k (stripe (p*m) l (k*u+p*d) s) i j =
      if i = u then stripe m l d s j else 0 := by
  have hd' : p*(m/l) ∣ p*m := Nat.mul_dvd_mul_left _ (Nat.div_dvd_of_dvd hd)
  have he : posAt p m k i j ≡ k*u+p*d [MOD p*m/l] ↔
      k*i+p*j ≡ k*u+p*d [MOD p*(m/l)] := by
    unfold posAt Nat.ModEq
    rw [Nat.mul_div_assoc p hd,Nat.mod_mod_of_dvd _ hd']
  have same (h : k*i+p*j ≡ k*u+p*d [MOD p*(m/l)]) : i = u := by
    have h₁ : k*i ≡ k*u [MOD p] := Nat.ModEq.add_right_cancel
      ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right p j)).trans
       (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right p d)).symm) (h.of_mul_right _)
    exact (h₁.cancel_left_of_coprime hc).eq_of_lt_of_lt hi hu
  unfold slices stripe
  by_cases h : i = u
  · subst u
    have hh : k*i+p*j ≡ k*i+p*d [MOD p*(m/l)] ↔ j ≡ d [MOD m/l] :=
      ⟨fun h => Nat.ModEq.mul_left_cancel' hp.ne' (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) h),
        fun h => Nat.ModEq.add (Nat.ModEq.refl _) (h.mul_left' p)⟩
    simp only [he,hh,if_true]
  · rw [if_neg h,if_neg (fun h' => h (same (he.mp h')))]

theorem stripe_common (hp : 0 < p) (hc : p.Coprime m) {d j : ℕ}
    (hd : d < m) (hj : j < m) (i : ℕ) (s : ℤ) :
    slices p m m (stripe (p*m) p (p*d) s) i j = if j = d then s else 0 := by
  have he : posAt p m m i j ≡ p*d [MOD p*m/p] ↔ j = d := by
    rw [Nat.mul_div_cancel_left _ hp]
    refine ⟨fun h => ?_,?_⟩
    · exact (((mod_slice p m i j).symm.trans h).cancel_left_of_coprime hc.symm).eq_of_lt_of_lt hj hd
    · rintro rfl;exact mod_slice p m i j
  simp only [slices,stripe,he]

end A60.Grid
end

noncomputable section
namespace A60.Grid
open Polynomial Finset
variable {p m k : ℕ} {z : ℂ}

theorem single_stripe (hp : 0 < p) (hm : 0 < m) (hc : p.Coprime k)
    (hs : Stripes m) (hl : ExactRule m) (hz : IsPrimitiveRoot z m)
    (a : ℕ → ℤ) (hw : weight (p*m) a ≤ 20) (hn : weight (p*m) a ≠ 0)
    (he : ∀ i, i < p → aeval z (row m (slices p m k a i)) = 0) :
    Stripe (p*m) (weight (p*m) a) a := by
  let A := slices p m k a
  rw [weight_slices hp hm hc] at hw hn ⊢
  obtain ⟨i,hi,hne⟩ : ∃ i, i < p ∧ weight m (A i) ≠ 0 := by
    by_contra! h
    exact hn (sum_eq_zero (fun i hi => h i (mem_range.mp hi)))
  have hiw := single_le_sum (f := fun j => weight m (A j))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
  obtain ⟨_,hd,h11,_⟩ := (hl hz (A i) (hiw.trans hw) (he i hi)).resolve_left hne
  have hj0 (j) (hj : j ∈ range p) (hji : j ≠ i) : weight m (A j) = 0 := by
    have hle := pair_budget (fun i => weight m (A i)) hw (mem_range.mp hj) hi hji
    rcases hl hz (A j) (by omega) (he j (mem_range.mp hj)) with h|⟨_,_,h,_⟩ <;> omega
  rw [sum_eq_single_of_mem i (mem_range.mpr hi) hj0]
  obtain ⟨d,s,hs',heq⟩ := hs hz (A i) (hiw.trans hw) (he i hi) hne
  refine ⟨k*i+p*d,s,hs',?_⟩
  intro x hx
  obtain ⟨b,j,hb,hj,rfl⟩ := index_cover hp hm hc hx
  change A b j = slices p m k (stripe _ _ _ _) b j
  rw [stripe_slice hp hc hd hi hb]
  by_cases h : b = i
  · subst b;rw [if_pos rfl];exact heq j hj
  rw [if_neg h]
  have hz' := hj0 b (mem_range.mpr hb) h
  have := (sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (A b j).natAbs)).mp hz' j
    (mem_range.mpr hj)
  omega

theorem full_stripe (hp : p.Prime) (hm : 0 < m) (hc : p.Coprime m) (hp' : 11 ≤ p)
    (hl : LargeRule m (p+1)) (hz : IsPrimitiveRoot z m) (a : ℕ → ℤ)
    (hw : weight (p*m) a ≤ 20)
    (he : ∀ i, i < p → aeval z (row m (slices p m m a i)) = aeval z (row m (slices p m m a 0)))
    (hne : aeval z (row m (slices p m m a 0)) ≠ 0) :
    Stripe (p*m) (weight (p*m) a) a := by
  let A := slices p m m a
  rw [weight_slices hp.pos hm hc] at hw ⊢
  rw [(common_slices hp hp' hl hz A hw he hne).1]
  have ha (i) (hi : i < p) : 1 ≤ weight m (A i) := by
    by_contra! h
    have he' := he i hi
    rw [weight_zero (A i) (by omega),map_zero] at he'
    exact hne he'.symm
  change (∑ i ∈ range p, weight m (A i)) ≤ 20 at hw
  obtain ⟨j,hj,hj'⟩ := sparse_row (p := p) (fun i => weight m (A i)) 2 (by omega)
  obtain ⟨d,hd,s,hs,hval⟩ := unit_at (n := m) (A j) (by have := ha j hj;omega)
  refine ⟨p*d,s,hs,?_⟩
  intro x hx
  obtain ⟨b,c,hb,hc',rfl⟩ := index_cover hp.pos hm hc hx
  have hle := row_budget ha hw hb
  have hh := equal_rows hl hz (A b) (A j) (by omega) (by omega)
    ((he b hb).trans (he j hj).symm)
  change A b c = slices p m m (stripe _ _ _ _) b c
  rw [hh c hc',hval c hc',stripe_common hp.pos hc hd hc']

end A60.Grid
end

noncomputable section
namespace A60.Grid
open Polynomial Finset
variable {p m k : ℕ} {z : ℂ}

theorem stripe_rule {q : ℕ} (hq : 0 < q) (hf : FactorsAbove q 11) : Stripes q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hq1 : q = 1
    · subst q
      intro _ a _ he hn
      have h : a 0 = 0 := by simpa [row_value] using he
      simp [weight,h] at hn
    let p := q.minFac
    let m := q/p
    have hp : Nat.Prime p := Nat.minFac_prime hq1
    have hd : p ∣ q := Nat.minFac_dvd q
    have heq : p*m = q := Nat.mul_div_cancel' hd
    have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hq hd) hp.pos
    have hlt : m < q := Nat.div_lt_self hq hp.one_lt
    have hsub (l) (hl : l ∣ m) : l ∣ q := by rw [← heq];exact dvd_mul_of_dvd_right hl p
    have hkp := hf p hp hd
    have hl : Stripes m := ih m hlt hm (fun l hp h => hf l hp (hsub l h))
    suffices ht : Stripes (p*m) by rw [heq] at ht;exact ht
    intro z hz a hw he hn
    have hr : IsPrimitiveRoot (z^p) m := hz.pow (Nat.mul_pos hp.pos hm) rfl
    have hr' : ExactRule m := exact_rule hm (fun l hp h => hf l hp (hsub l h))
    by_cases hd' : p ∣ m
    · have hsubs (l : ℕ) (_hl : l.Prime) (h : l ∣ p) : l ∣ m := dvd_trans h hd'
      have he₁ := eval_slices hp.pos hm (Nat.coprime_one_right p) hz a
      simp only [pow_one] at he₁
      rw [he₁,residue_iff hp.pos hm hsubs hz] at he
      exact single_stripe hp.pos hm (Nat.coprime_one_right p) hl hr' hr a hw hn he
    have hc := hp.coprime_iff_not_dvd.mpr hd'
    rw [eval_slices hp.pos hm hc hz,slice_iff hp hm hc hz] at he
    by_cases hv : aeval (z^p) (row m (slices p m m a 0)) = 0
    · exact single_stripe hp.pos hm hc hl hr' hr a hw hn (fun i hi => (he i hi).trans hv)
    have hlarge : FactorsAbove m (p+1) := by
      intro l hl hd₁
      have hle : p ≤ l := Nat.minFac_le_of_dvd hl.two_le (hsub l hd₁)
      have hne : p ≠ l := by intro e; exact hd' (e.symm ▸ hd₁)
      omega
    exact full_stripe hp hm hc hkp (large_rule hm (by omega) hlarge) hr a hw he hv

end A60.Grid
end

noncomputable section
namespace A60.Grid
open Polynomial Finset
variable {p m k : ℕ} {z : ℂ}

def Minus (a b : ℕ → ℤ) : ℕ → ℤ := fun i => a i - b i

/-- A single exceptional prime line, plus a linear combination of the p-lines. -/
structure Anomaly (p m : ℕ) (a : ℕ → ℤ) (l d : ℕ) (s : ℤ) : Prop where
  prime : l.Prime
  divides : l ∣ m
  large : 11 ≤ l
  sign : s = 1 ∨ s = -1
  periodic : Periodic p m (Minus a (stripe (p*m) l d s))
  estimate : ∃ x : ℤ, total (p*m) a = p*x + s*l ∧
    l + (p-2)*x.natAbs ≤ weight (p*m) a

def Decompose (p m : ℕ) : Prop :=
  ∀ {z : ℂ}, IsPrimitiveRoot z (p*m) → ∀ a, weight (p*m) a ≤ 20 →
    aeval z (row (p*m) a) = 0 →
    Periodic p m a ∨ ∃ l d s, Anomaly p m a l d s

theorem stripe_total {q l d : ℕ} {s : ℤ} {a : ℕ → ℤ}
    (h : SameRow q a (stripe q l d s)) (hs : s = 1 ∨ s = -1) :
    total q a = s * weight q a := by
  rw [total,weight,Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [h _ (mem_range.mp hi),stripe]
  split <;> rcases hs with rfl|rfl <;> simp

theorem minus_stripe (hl : ExactRule m) (ht : Stripes m) (hz : IsPrimitiveRoot z m)
    (a b : ℕ → ℤ) (hw : weight m a + weight m b ≤ 20)
    (he : aeval z (row m a) = aeval z (row m b)) (hd : ¬SameRow m a b) :
    ∃ l d s, Nat.Prime l ∧ l ∣ m ∧ 11 ≤ l ∧ l ≤ weight m a + weight m b ∧
      (s = 1 ∨ s = -1) ∧ SameRow m (Minus a b) (stripe m l d s) ∧
      total m a - total m b = s*l := by
  let c := Minus a b
  have he' : aeval z (row m c) = 0 := by
    rw [row_value,row_value] at he
    simp only [row_value,c,Minus,Int.cast_sub,sub_mul,sum_sub_distrib,he,sub_self]
  have hle : weight m c ≤ weight m a+weight m b := row_difference a b m
  have hne : weight m c ≠ 0 := by
    intro h0
    apply hd
    intro j hj
    have hh := (sum_eq_zero_iff_of_nonneg
      (fun i _ => Nat.zero_le (c i).natAbs)).mp h0 j (mem_range.mpr hj)
    dsimp [c,Minus] at hh
    omega
  obtain ⟨hp,hd',h11,_⟩ := (hl hz c (hle.trans hw) he').resolve_left hne
  obtain ⟨d,s,hs,hs'⟩ := ht hz c (hle.trans hw) he' hne
  exact ⟨_,d,s,hp,hd',h11,hle,hs,hs',by rw [← stripe_total hs' hs];simp [c,Minus,total,sum_sub_distrib]⟩

end A60.Grid
end

noncomputable section
namespace A60.Grid
open Polynomial Finset
variable {p m k : ℕ} {z : ℂ}

theorem decomp_separated (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hm : 0 < m) (hc : p.Coprime m)
    (hl : ExactRule m) (hs' : Stripes m) : Decompose p m := by
  intro z hz a hw he
  have hr : IsPrimitiveRoot (z^p) m := hz.pow (Nat.mul_pos hp.pos hm) rfl
  rw [eval_slices hp.pos hm hc hz,slice_iff hp hm hc hz] at he
  rw [weight_slices hp.pos hm hc] at hw
  let A := slices p m m a
  by_cases ht : ∀ i, i < p → SameRow m (A i) (A 0)
  · exact Or.inl (periodic_of_all hp.pos hm hc a ht)
  right
  obtain ⟨i,j,hi,hj,hij,hd,hh⟩ := one_outlier hp3 hl hr A hw he ht
  obtain ⟨l,d,s,hl',hld,h11,hb,hsig,hstripe,ht'⟩ := minus_stripe hl hs' hr (A i) (A j) (pair_budget _ hw hi hj hij)
    ((he i hi).trans (he j hj).symm) hd
  have hw' : weight (p*m) a = weight m (A i)+(p-1)*weight m (A j) := by
    rw [weight_slices hp.pos hm hc,← sum_erase_add _ _ (mem_range.mpr hi),
      sum_congr rfl (g := fun _ => weight m (A j))
        (fun l h => (hh l (mem_range.mp (mem_erase.mp h).2) (mem_erase.mp h).1).weight_eq),
      sum_const,card_erase_of_mem (mem_range.mpr hi),card_range,smul_eq_mul,add_comm]
  have hs : total (p*m) a = total m (A i)+((p:ℤ)-1)*total m (A j) := by
    rw [total_slices hp.pos hm hc,← sum_erase_add _ _ (mem_range.mpr hi),
      sum_congr rfl (g := fun _ => total m (A j))
        (fun l h => (hh l (mem_range.mp (mem_erase.mp h).2) (mem_erase.mp h).1).total_eq),
      sum_const,card_erase_of_mem (mem_range.mpr hi),card_range,nsmul_eq_mul,Nat.cast_sub (by omega),
      Nat.cast_one,add_comm]
  refine ⟨l,m*i+p*d,s,hl',hld,h11,hsig,?_,total m (A j),?_,?_⟩
  · let B := Minus a (stripe (p*m) l (m*i+p*d) s)
    have same (b) (h : b < p) : SameRow m (slices p m m B b) (A j) := by
      intro c hcm
      change A b c - slices p m m (stripe _ _ _ _) b c = _
      rw [stripe_slice hp.pos hc hld hi h]
      by_cases hbi : b = i
      · subst b
        have hu := hstripe c hcm
        rw [if_pos rfl,← hu,Minus]
        ring
      · rw [if_neg hbi,sub_zero,hh b h hbi c hcm]
    apply periodic_of_all hp.pos hm hc
    exact fun b h c hcm => (same b h c hcm).trans (same 0 hp.pos c hcm).symm
  · rw [hs,← ht']
    ring
  · have hle := Nat.mul_le_mul_left (p-2) (total_le m (A j))
    rw [hw',show p-1 = p-2+1 by omega,add_mul,one_mul]
    omega

end A60.Grid
end

noncomputable section
namespace A60.Grid
open Polynomial Finset
variable {p m k : ℕ} {z : ℂ}

theorem decomp_repeated (hp : Nat.Prime p) (hm : 0 < m)
    (hl : Decompose p m) : Decompose p (p*m) := by
  intro z hz a hw he
  have hpm := Nat.mul_pos hp.pos hm
  have hsubs (q : ℕ) (_hq : q.Prime) (h : q ∣ p) : q ∣ p*m := dvd_mul_of_dvd_left h m
  have he₁ := eval_slices hp.pos hpm (Nat.coprime_one_right p) hz a
  simp only [pow_one] at he₁
  rw [he₁,residue_iff hp.pos hpm hsubs hz] at he
  rw [weight_slices hp.pos hpm (Nat.coprime_one_right p)] at hw
  let A := slices p (p*m) 1 a
  have ht (i) (hi : i < p) :
      Periodic p m (A i) ∨ (∃ l d s, Anomaly p m (A i) l d s) := by
    have hle := single_le_sum (f := fun b => weight (p*m) (A b))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
    exact hl (hz.pow (Nat.mul_pos hp.pos hpm) rfl) _ (hle.trans hw) (he _ hi)
  by_cases hg : ∀ i, i < p → Periodic p m (A i)
  · exact Or.inl (periodic_lift hp.pos a hg)
  right
  push Not at hg
  obtain ⟨i,hi,hi'⟩ := hg
  obtain ⟨l,d,s,hx⟩ := (ht i hi).resolve_left hi'
  obtain ⟨x,hsum,hbound⟩ := hx.estimate
  have hl' := hx.large
  have hrest (j) (hj : j ∈ (range p).erase i) : Periodic p m (A j) := by
    obtain ⟨hji,hj⟩ := mem_erase.mp hj
    rcases ht j (mem_range.mp hj) with h | ⟨l',_,_,h⟩
    · exact h
    · have hle := pair_budget (fun j => weight (p*m) (A j)) hw (mem_range.mp hj) hi hji
      have := h.large
      obtain ⟨_,_,_⟩ := h.estimate
      omega
  have hdiv : (p:ℤ) ∣ ∑ j ∈ (range p).erase i, total (p*m) (A j) :=
    dvd_sum fun j hj => periodic_dvd (hrest j hj)
  have ht' : (∑ j ∈ (range p).erase i, total (p*m) (A j)).natAbs ≤
      ∑ j ∈ (range p).erase i, weight (p*m) (A j) := by
    generalize (range p).erase i = R
    induction R using Finset.induction_on with
    | empty => simp
    | @insert b R hb ih =>
      rw [sum_insert hb,sum_insert hb]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (total_le _ _) ih)
  refine ⟨l,1*i+p*d,s,hx.prime,dvd_mul_of_dvd_right hx.divides p,hx.large,hx.sign,?_,?_⟩
  · apply periodic_lift hp.pos
    intro b hb
    let C := Minus a (stripe (p*(p*m)) l (1*i+p*d) s)
    have hc (j : ℕ) : slices p (p*m) 1 C b j = A b j -
        (if b = i then stripe (p*m) l d s j else 0) := by
      change A b j - slices p (p*m) 1 (stripe _ _ _ _) b j = _
      rw [stripe_slice hp.pos (Nat.coprime_one_right p) (dvd_mul_of_dvd_right hx.divides p) hi hb]
    intro u hu v hv huv
    rw [hc u,hc v]
    by_cases heq : b = i
    · subst b
      simp only [if_true]
      exact hx.periodic _ hu _ hv huv
    · simp only [if_neg heq,sub_zero]
      exact hrest b (mem_erase.mpr ⟨heq,mem_range.mpr hb⟩) _ hu _ hv huv
  obtain ⟨y,hy⟩ := hdiv
  rw [hy,Int.natAbs_mul,Int.natAbs_natCast] at ht'
  rw [weight_slices hp.pos hpm (Nat.coprime_one_right p),
    total_slices hp.pos hpm (Nat.coprime_one_right p),
    ← add_sum_erase (range p) (fun i => weight (p*m) (slices p (p*m) 1 a i)) (mem_range.mpr hi),
    ← add_sum_erase (range p)
      (fun i => total (p*m) (slices p (p*m) 1 a i)) (mem_range.mpr hi)]
  change ∃ c : ℤ, total (p*m) (A i) + (∑ j ∈ (range p).erase i, total (p*m) (A j)) = p*c+s*l ∧
    l+(p-2)*c.natAbs ≤ weight (p*m) (A i) + ∑ j ∈ (range p).erase i, weight (p*m) (A j)
  refine ⟨x+y,?_,?_⟩
  · rw [hsum,hy];ring
  · have h1 := Nat.mul_le_mul_left (p-2) (Int.natAbs_add_le x y)
    have h2 := Nat.mul_le_mul_right y.natAbs (Nat.sub_le p 2)
    rw [mul_add] at h1
    omega

theorem decompose_rule (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hm : 0 < m)
    (hf : Alone p m) : Decompose p m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hd : p ∣ m
    · have hn := Nat.div_pos (Nat.le_of_dvd hm hd) hp.pos
      have hh : Decompose p (m/p) := ih (m/p) (Nat.div_lt_self hm hp.one_lt) hn
        (fun l hl h => hf l hl (dvd_trans h (Nat.div_dvd_of_dvd hd)))
      have h : Decompose p (p*(m/p)) := decomp_repeated hp hn hh
      rw [Nat.mul_div_cancel' hd] at h
      exact h
    · have hlarge : FactorsAbove m 11 := by
        intro l hl h
        exact (hf l hl h).resolve_left (by rintro rfl; contradiction)
      exact decomp_separated hp hp3 hm (hp.coprime_iff_not_dvd.mpr hd) (exact_rule hm hlarge)
        (stripe_rule hm hlarge)

end A60.Grid
end

noncomputable section
namespace A60.Grid
open Polynomial Finset
variable {p m k : ℕ} {z : ℂ}

variable {l d : ℕ} {s : ℤ} {a : ℕ → ℤ}

theorem Anomaly.step (h : Anomaly p m a l d s) (hp : 3 ≤ p) (hp' : p < 11)
    (hm : 0 < m) :
    0 < p*m/l ∧ p*m/l ≤ m ∧ ¬p*m/l ∣ m ∧ p*m/l ∣ p*m := by
  have hl := h.large
  have hd := h.divides
  have he := Nat.mul_div_cancel' hd
  have ht : 0 < m/l := Nat.div_pos (Nat.le_of_dvd hm hd) h.prime.pos
  refine ⟨?_,?_,?_,Nat.div_dvd_of_dvd (dvd_mul_of_dvd_right hd p)⟩
  · rw [Nat.mul_div_assoc p hd]
    exact Nat.mul_pos (by omega) ht
  · rw [Nat.mul_div_assoc p hd]
    exact (Nat.mul_le_mul_right _ (show p ≤ l by omega)).trans_eq he
  · rw [Nat.mul_div_assoc p hd]
    intro hbad
    have h1 : p*(m/l) ∣ l*(m/l) := he.symm ▸ hbad
    have h2 := (h.prime.dvd_iff_eq (show p ≠ 1 by omega)).mp (Nat.dvd_of_mul_dvd_mul_right ht h1)
    omega

theorem Anomaly.center (h : Anomaly p m a l d s) (hp : 3 ≤ p) (hp' : p < 11)
    (ho : Odd (p*m)) (hs : ∀ i, 0 < i → i < p*m → a (p*m-i) = a i) :
    Anomaly p m a l 0 s := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun hz => by simp [hz] at ho
  obtain ⟨hg,hgm,hn,hd⟩ := h.step hp hp' hm
  let g := p*m/l
  let i := d%g
  have hi : i < g := Nat.mod_lt _ hg
  have hid : i ≡ d [MOD g] := Nat.mod_modEq _ _
  have hq := Nat.mul_le_mul_right m hp
  have hij : i ≡ i+m [MOD m] := by simp [Nat.ModEq]
  have hj : ¬ i+m ≡ d [MOD g] := by
    intro he
    have h₁ : i+m ≡ i+0 [MOD g] := by simpa using he.trans hid.symm
    exact hn (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel (Nat.ModEq.refl i) h₁))
  have hc : d ≡ 0 [MOD g] := by
    by_cases hz : i = 0
    · exact hid.symm.trans (hz ▸ Nat.ModEq.refl _)
    have hiq : i < p*m := by change g ≤ m at hgm; omega
    have hjq : i+m < p*m := by change g ≤ m at hgm; omega
    have h1 := h.periodic i hiq (i+m) hjq hij
    have h2 := h.periodic (p*m-i) (by omega) (p*m-(i+m)) (by omega)
      ((Nat.ModEq.refl _).sub hiq.le hjq.le hij)
    unfold Minus stripe at h1 h2
    rw [if_pos hid,if_neg hj] at h1
    rw [hs i (by omega) hiq,hs (i+m) (by omega) hjq] at h2
    have ha : p*m-i ≡ d [MOD g] := by
      by_contra he
      rw [if_neg he] at h2
      have := h.sign
      split at h2 <;> omega
    have he := (ha.trans hid.symm).add_right i
    rw [Nat.sub_add_cancel hiq.le,← two_mul] at he
    have hf := he.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)
    have hco := (Nat.coprime_two_right.mpr ho).of_dvd_left hd
    exact hid.symm.trans (Nat.modEq_zero_iff_dvd.mpr
      (hco.dvd_of_dvd_mul_left (Nat.modEq_zero_iff_dvd.mp hf)))
  have he : stripe (p*m) l d s = stripe (p*m) l 0 s := by
    funext j
    have hiff : j ≡ d [MOD g] ↔ j ≡ 0 [MOD g] :=
      ⟨fun hh => hh.trans hc,fun hh => hh.trans hc.symm⟩
    unfold stripe
    by_cases hx : j ≡ d [MOD g]
    · rw [if_pos hx,if_pos (hiff.mp hx)]
    · rw [if_neg hx,if_neg (mt hiff.mpr hx)]
  exact ⟨h.prime,h.divides,h.large,h.sign,he ▸ h.periodic,h.estimate⟩

end A60.Grid
end

noncomputable section
namespace A60.Words
open Grid Finset
variable {m N k p : ℕ}

theorem mirror_symm (v : V (Fin m)) (i : ℕ) (hi : 0 < i) (hi' : i < 2*m+1) :
    mirror v (2*m+1-i) = mirror v i := by
  by_cases h : i ≤ m
  · let j : Fin m := ⟨i-1,by omega⟩
    rw [show 2*m+1-i = 2*m-j.val by dsimp [j];omega,mirror_last]
    exact (show mirror v i = v j from (show j.val+1 = i by dsimp [j];omega) ▸ mirror_first v j).symm
  · let j : Fin m := ⟨2*m-i,by omega⟩
    rw [show 2*m+1-i = j.val+1 by dsimp [j];omega,mirror_first]
    have h' := mirror_last v j
    rw [show 2*m-j.val = i by dsimp [j];omega] at h'
    exact h'.symm

theorem odd_decompose (he : N%2 = 0) (hn : N+1 = p*k)
    (hp : p = 3 ∨ p = 5 ∨ p = 7) (hf : Alone p k) (v : V (Fin (N/2)))
    (hw : Words.weight v ≤ 10) (hz : freq (Checks.oddList N) v = 0) :
    Periodic p k (mirror v) ∨ ∃ l s, Anomaly p k (mirror v) l 0 s := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h] at hn
  have hp' : Nat.Prime p := by rcases hp with rfl|rfl|rfl <;> decide
  have hr : IsPrimitiveRoot (zeta N ^ 2) (N+1) := (primitive_zeta N).pow (by omega) rfl
  have hw' : Grid.weight (N+1) (mirror v) = 2*Words.weight v := by
    rw [show N+1 = 2*(N/2)+1 by omega,mirror_weight]
  have h := odd_eval he v
  rw [hz,Complex.ofReal_zero] at h
  rw [hn] at hr hw' h
  rcases decompose_rule hp' (by omega) hk hf hr _ (by rw [hw'];omega) h with h|⟨l,d,s,h⟩
  · exact Or.inl h
  · have hh : p*k = 2*(N/2)+1 := by omega
    exact Or.inr ⟨l,s,h.center (by omega) (by omega) ⟨_,hh⟩ (by rw [hh];exact mirror_symm v)⟩

theorem positive_anomaly {l : ℕ} {s : ℤ} {v : V (Fin m)}
    (hq : p*k = 2*m+1) (hp : p = 3 ∨ p = 5 ∨ p = 7)
    (hw : Words.weight v ≤ 10) (hc : charge v = 2) (h : Anomaly p k (mirror v) l 0 s) :
    (p = 3 ∧ ((l = 11 ∧ s = -1) ∨ (l = 13 ∧ s = 1))) ∨
    (p = 5 ∧ l = 11 ∧ s = -1) ∨ (p = 7 ∧ l = 11 ∧ s = 1) := by
  obtain ⟨x,he,hb⟩ := h.estimate
  rw [hq,mirror_total,hc] at he
  rw [hq,mirror_weight] at hb
  have hl := h.prime
  have hl' := h.large
  have hl'' : l ≤ 20 := by omega
  have hv : l = 11 ∨ l = 13 ∨ l = 17 ∨ l = 19 := by
    interval_cases l <;> first | decide | norm_num at hl
  rcases hp with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl|rfl <;>
    rcases h.sign with rfl|rfl <;> norm_num at hb he ⊢ <;> omega

end A60.Words
end
