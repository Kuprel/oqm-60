import A60.Interaction

/-! Strengthening the large-prime theorem. A nonzero short relation has
    prime weight, and no cancellation occurs among its coefficients. -/

noncomputable section
namespace A60.Grid
open Polynomial Finset
variable {p m k : ℕ} {z : ℂ}

def total (m : ℕ) (a : ℕ → ℤ) := ∑ i ∈ range m, a i

theorem total_le (m : ℕ) (a : ℕ → ℤ) : (total m a).natAbs ≤ weight m a := by
  have h : ∀ s : Finset ℕ, (∑ j ∈ s, a j).natAbs ≤ ∑ j ∈ s, (a j).natAbs := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
  exact h _

theorem total_slices (hp : 0 < p) (hm : 0 < m) (hc : p.Coprime k) (a : ℕ → ℤ) :
    total (p*m) a = ∑ i ∈ range p, total m (slices p m k a i) := reindex hp hm hc a

theorem total_parity (m : ℕ) (a : ℕ → ℤ) :
    (weight m a:ℤ) % 2 = total m a % 2 := by
  unfold total weight
  rw [Nat.cast_sum]
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,sum_range_succ];omega

def Exact (q w : ℕ) (x : ℤ) : Prop :=
  w = 0 ∨ (Nat.Prime w ∧ w ∣ q ∧ 11 ≤ w ∧ x.natAbs = w)

def ExactRule (q : ℕ) : Prop :=
  ∀ {z : ℂ}, IsPrimitiveRoot z q → ∀ a, weight q a ≤ 20 →
    aeval z (row q a) = 0 → Exact q (weight q a) (total q a)

theorem exact_separate {a : ℕ → ℕ → ℤ}
    (hw : (∑ i ∈ range p, weight m (a i)) ≤ 20)
    (h : ∀ i, i < p → Exact m (weight m (a i)) (total m (a i))) :
    Exact (p*m) (∑ i ∈ range p, weight m (a i)) (∑ i ∈ range p, total m (a i)) := by
  by_cases h0 : ∀ i, i < p → weight m (a i) = 0
  · exact Or.inl (sum_eq_zero fun i hi => h0 i (mem_range.mp hi))
  push Not at h0
  obtain ⟨i,hi,hn⟩ := h0
  obtain ⟨hp,hd,hl,ht⟩ := (h i hi).resolve_left hn
  have hh (j) (hj : j ∈ range p) (hji : j ≠ i) : weight m (a j) = 0 := by
    have hle := pair_budget _ hw (mem_range.mp hj) hi hji
    rcases h j (mem_range.mp hj) with hh|⟨_,_,hh,_⟩ <;> omega
  have hh' (j) (hj : j ∈ range p) (hji : j ≠ i) : total m (a j) = 0 := by
    have := hh j hj hji
    have := total_le m (a j)
    omega
  rw [sum_eq_single_of_mem i (mem_range.mpr hi) hh,sum_eq_single_of_mem i (mem_range.mpr hi) hh']
  exact Or.inr ⟨hp,dvd_mul_of_dvd_right hd p,hl,ht⟩

end A60.Grid
end

noncomputable section
namespace A60.Grid
open Polynomial Finset
variable {p m k : ℕ} {z : ℂ}

theorem exact_common (hp : p.Prime) (hp' : 11 ≤ p) (hl : LargeRule m (p+1))
    (hz : IsPrimitiveRoot z m) (a : ℕ → ℕ → ℤ)
    (hw : (∑ i ∈ range p, weight m (a i)) ≤ 20)
    (he : ∀ i, i < p → aeval z (row m (a i)) = aeval z (row m (a 0)))
    (hne : aeval z (row m (a 0)) ≠ 0) :
    Exact (p*m) (∑ i ∈ range p, weight m (a i)) (∑ i ∈ range p, total m (a i)) := by
  have ha (i) (hi : i < p) : 1 ≤ weight m (a i) := by
    by_contra! h
    have he' := he i hi
    rw [weight_zero (a i) (by omega),map_zero] at he'
    exact hne he'.symm
  obtain ⟨j,hj,hj'⟩ := sparse_row (p := p) (fun i => weight m (a i)) 2 (by omega)
  have ht (i) (hi : i ∈ range p) : total m (a i) = total m (a j) := by
    have hb := row_budget ha hw (mem_range.mp hi)
    have hji := ha j hj
    have hr := equal_rows hl hz (a i) (a j) (by omega) (by omega)
      ((he i (mem_range.mp hi)).trans (he j hj).symm)
    exact sum_congr rfl fun r h => hr r (mem_range.mp h)
  have hu : (total m (a j)).natAbs = 1 := by
    have := ha j hj
    have := total_le m (a j)
    have := total_parity m (a j)
    omega
  rw [(common_slices hp hp' hl hz a hw he hne).1,sum_congr rfl ht,sum_const,
    card_range,nsmul_eq_mul]
  exact Or.inr ⟨hp,dvd_mul_right _ _,hp',by simp [Int.natAbs_mul,hu]⟩

theorem exact_rule {q : ℕ} (hq : 0 < q) (hf : FactorsAbove q 11) : ExactRule q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hq1 : q = 1
    · subst q
      intro _ a _ he
      have h : a 0 = 0 := by simpa [row_value] using he
      exact Or.inl (by simp [weight,h])
    let p := q.minFac
    let m := q/p
    have hp : Nat.Prime p := Nat.minFac_prime hq1
    have hd : p ∣ q := Nat.minFac_dvd q
    have heq : p*m = q := Nat.mul_div_cancel' hd
    have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hq hd) hp.pos
    have hlt : m < q := Nat.div_lt_self hq hp.one_lt
    have hsub (l) (hl : l ∣ m) : l ∣ q := by rw [← heq];exact dvd_mul_of_dvd_right hl p
    have hkp := hf p hp hd
    have hl : ExactRule m := ih m hlt hm (fun l hp h => hf l hp (hsub l h))
    suffices ht : ExactRule (p*m) by rw [heq] at ht;exact ht
    intro z hz a hw he
    have hr : IsPrimitiveRoot (z^p) m := hz.pow (Nat.mul_pos hp.pos hm) rfl
    have split (k) (hc : p.Coprime k) (h : ∀ i, i < p →
          aeval (z^p) (row m (slices p m k a i)) = 0) :
        Exact (p*m) (weight (p*m) a) (total (p*m) a) := by
      rw [weight_slices hp.pos hm hc,total_slices hp.pos hm hc]
      have hw' := hw
      rw [weight_slices hp.pos hm hc] at hw'
      apply exact_separate hw'
      intro i hi
      have hle := single_le_sum (f := fun j => weight m (slices p m k a j))
        (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
      exact hl hr _ (hle.trans hw') (h i hi)
    by_cases hd' : p ∣ m
    · have hsubs (l : ℕ) (_hl : l.Prime) (h : l ∣ p) : l ∣ m := dvd_trans h hd'
      have he₁ := eval_slices hp.pos hm (Nat.coprime_one_right p) hz a
      simp only [pow_one] at he₁
      rw [he₁,residue_iff hp.pos hm hsubs hz] at he
      exact split 1 (Nat.coprime_one_right p) he
    have hc := hp.coprime_iff_not_dvd.mpr hd'
    rw [eval_slices hp.pos hm hc hz,slice_iff hp hm hc hz] at he
    by_cases hv : aeval (z^p) (row m (slices p m m a 0)) = 0
    · exact split m hc (fun i hi => (he i hi).trans hv)
    have hlarge : FactorsAbove m (p+1) := by
      intro l hl hd₁
      have hle : p ≤ l := Nat.minFac_le_of_dvd hl.two_le (hsub l hd₁)
      have hne : p ≠ l := by intro e; exact hd' (e.symm ▸ hd₁)
      omega
    rw [weight_slices hp.pos hm hc] at hw ⊢
    rw [total_slices hp.pos hm hc]
    exact exact_common hp hkp (large_rule hm (by omega) hlarge) hr _ hw he hv

end A60.Grid
end

noncomputable section
namespace A60.Grid
open Polynomial Finset
variable {p m k : ℕ} {z : ℂ}

def SameRow (m : ℕ) (a b : ℕ → ℤ) := ∀ j, j < m → a j = b j

theorem SameRow.weight_eq {a b : ℕ → ℤ} (h : SameRow m a b) :
    weight m a = weight m b :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem SameRow.total_eq {a b : ℕ → ℤ} (h : SameRow m a b) :
    total m a = total m b := sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem deviation (hl : ExactRule m) (hz : IsPrimitiveRoot z m) (a b : ℕ → ℤ)
    (hw : weight m a + weight m b ≤ 20)
    (he : aeval z (row m a) = aeval z (row m b)) (hd : ¬ SameRow m a b) :
    ∃ l, Nat.Prime l ∧ l ∣ m ∧ 11 ≤ l ∧ l ≤ weight m a + weight m b ∧
      (total m a - total m b).natAbs = l ∧ weight m a % 2 ≠ weight m b % 2 := by
  let c := fun i => a i-b i
  have he' : aeval z (row m c) = 0 := by
    rw [row_value,row_value] at he
    simp only [row_value,c,Int.cast_sub,sub_mul,sum_sub_distrib,he,sub_self]
  have hle := row_difference a b m
  have hne : weight m c ≠ 0 := by
    intro h0
    apply hd
    intro j hj
    have he'' := (sum_eq_zero_iff_of_nonneg
      (fun i _ => Nat.zero_le (c i).natAbs)).mp h0 j (mem_range.mpr hj)
    dsimp [c] at he''
    omega
  obtain ⟨hp,hd',h11,ht⟩ := (hl hz c (hle.trans hw) he').resolve_left hne
  have hc : total m c = total m a - total m b := by simp [total,c,sum_sub_distrib]
  rw [hc] at ht
  refine ⟨_,hp,hd',h11,hle,ht,?_⟩
  obtain ⟨u,hu⟩ := hp.odd_of_ne_two (by omega)
  have := total_parity m a
  have := total_parity m b
  omega

theorem periodic_of_all (hp : 0 < p) (hm : 0 < m) (hc : p.Coprime m) (a : ℕ → ℤ)
    (h : ∀ i, i < p → SameRow m (slices p m m a i) (slices p m m a 0)) :
    Periodic p m a := by
  have index (x) (hx : x < p*m) :
      ∃ b c, b < p ∧ c < m ∧ posAt p m m b c = x := by
    have hx' := mem_range.mpr hx
    rw [← index_image hp hm hc] at hx'
    obtain ⟨⟨b,c⟩,h',rfl⟩ := mem_image.mp hx'
    exact ⟨b,c,mem_range.mp (mem_product.mp h').1,mem_range.mp (mem_product.mp h').2,rfl⟩
  intro i hi j hj hij
  obtain ⟨b,c,hb,hc',rfl⟩ := index i hi
  obtain ⟨d,f,hd,hf,rfl⟩ := index j hj
  have hcf := (mod_slice p m b c).symm.trans (hij.trans (mod_slice p m d f))
  have eq := (hcf.cancel_left_of_coprime hc.symm).eq_of_lt_of_lt hc' hf
  subst f
  exact (h b hb c hc').trans (h d hd c hc').symm

end A60.Grid
end

noncomputable section
namespace A60.Grid
open Polynomial Finset
variable {p m k : ℕ} {z : ℂ}

def Outlier (p m w : ℕ) (s : ℤ) : Prop := ∃ l : ℕ, ∃ x : ℤ,
  Nat.Prime l ∧ l ∣ m ∧ 11 ≤ l ∧ l+(p-2)*x.natAbs ≤ w ∧ (s-p*x).natAbs = l

def Restricted (p m : ℕ) : Prop :=
  ∀ {z : ℂ}, IsPrimitiveRoot z (p*m) → ∀ a, weight (p*m) a ≤ 20 →
    aeval z (row (p*m) a) = 0 →
    Periodic p m a ∨ Outlier p m (weight (p*m) a) (total (p*m) a)

theorem remaining_rows {w : ℕ → ℕ} (hw : (∑ i ∈ range p, w i) ≤ 20)
    {i j : ℕ} (hi : i < p) (hj : j < p) (hij : i ≠ j) (hl : 11 ≤ w i+w j)
    {a b : ℕ} (ha : a < p) (hai : a ≠ i) (haj : a ≠ j)
    (hb : b < p) (hbi : b ≠ i) (hbj : b ≠ j) (hab : a ≠ b) : w a + w b < 11 := by
  let R := ((range p).erase j).erase i
  have hs := sum_erase_add (range p) w (mem_range.mpr hj)
  have hs' := sum_erase_add ((range p).erase j) w
    (mem_erase.mpr ⟨hij,mem_range.mpr hi⟩)
  have hA : a ∈ R := by simp [R,ha,hai,haj]
  have hB : b ∈ R := by simp [R,hb,hbi,hbj]
  have hh := sum_erase_add R w hB
  have hl' := single_le_sum (f := w) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨hab,hA⟩ : a ∈ R.erase b)
  unfold R at *
  omega

theorem one_outlier (hp : 3 ≤ p) (hl : ExactRule m) (hz : IsPrimitiveRoot z m)
    (a : ℕ → ℕ → ℤ) (hw : (∑ i ∈ range p, weight m (a i)) ≤ 20)
    (he : ∀ i, i < p → aeval z (row m (a i)) = aeval z (row m (a 0)))
    (hd : ¬∀ i, i < p → SameRow m (a i) (a 0)) :
    ∃ i j : ℕ, i < p ∧ j < p ∧ i ≠ j ∧ ¬SameRow m (a i) (a j) ∧
      ∀ k, k < p → k ≠ i → SameRow m (a k) (a j) := by
  have dev {i j} (hi : i < p) (hj : j < p) (hij : ¬SameRow m (a i) (a j)) :
      11 ≤ weight m (a i)+weight m (a j) ∧ weight m (a i)%2 ≠ weight m (a j)%2 := by
    have hne : i ≠ j := by rintro rfl;exact hij (fun _ _ => rfl)
    obtain ⟨_,_,_,hh,hh',_,hneq⟩ := deviation hl hz _ _ (pair_budget _ hw hi hj hne)
      ((he i hi).trans (he j hj).symm) hij
    exact ⟨hh.trans hh',hneq⟩
  push Not at hd
  obtain ⟨i,hi,hn⟩ := hd
  have hi' : i ≠ 0 := by rintro rfl;exact hn (fun _ _ => rfl)
  have h0 : 0 < p := by omega
  obtain ⟨hw',hne⟩ := dev hi h0 hn
  obtain ⟨j,hj,hji,hj0⟩ : ∃ j, j < p ∧ j ≠ i ∧ j ≠ 0 := by
    by_cases h : i = 1
    · exact ⟨2,by omega⟩
    · exact ⟨1,by omega⟩
  have ht (k) (hk : k < p) (hki : k ≠ i) (hk0 : k ≠ 0) : SameRow m (a k) (a j) := by
    by_cases he : k = j
    · subst k;intro _ _;rfl
    by_contra hh
    exact (not_lt.mpr (dev hk hj hh).1)
      (remaining_rows hw hi h0 hi' hw' hk hki hk0 hj hji hj0 he)
  by_cases hs : SameRow m (a j) (a 0)
  · refine ⟨i,0,hi,h0,hi',hn,?_⟩
    intro k hk hki l hl
    by_cases hk0 : k = 0
    · rw [hk0]
    exact (ht k hk hki hk0 _ hl).trans (hs _ hl)
  · have hji' : SameRow m (a j) (a i) := by
      by_contra h
      have := (dev hj h0 hs).2
      have := (dev hj hi h).2
      omega
    refine ⟨0,i,h0,hi,hi'.symm,fun h => hn (fun l hl => (h l hl).symm),?_⟩
    intro k hk hk0 l hl
    by_cases hki : k = i
    · rw [hki]
    exact (ht k hk hki hk0 _ hl).trans (hji' _ hl)

end A60.Grid
end

noncomputable section
namespace A60.Grid
open Polynomial Finset
variable {p m k : ℕ} {z : ℂ}

theorem separated_rule (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hm : 0 < m) (hc : p.Coprime m)
    (hl : ExactRule m) : Restricted p m := by
  intro z hz a hw he
  have hr : IsPrimitiveRoot (z^p) m := hz.pow (Nat.mul_pos hp.pos hm) rfl
  rw [eval_slices hp.pos hm hc hz,slice_iff hp hm hc hz] at he
  rw [weight_slices hp.pos hm hc] at hw
  let A := slices p m m a
  by_cases ht : ∀ i, i < p → SameRow m (A i) (A 0)
  · exact Or.inl (periodic_of_all hp.pos hm hc a ht)
  right
  obtain ⟨i,j,hi,hj,hij,hd,hh⟩ := one_outlier hp3 hl hr A hw he ht
  obtain ⟨l,hl',hld,h11,hb,ht'⟩ := deviation hl hr (A i) (A j) (pair_budget _ hw hi hj hij)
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
  refine ⟨l,total m (A j),hl',hld,h11,?_,?_⟩
  · have hle := Nat.mul_le_mul_left (p-2) (total_le m (A j))
    rw [hw',show p-1 = p-2+1 by omega,add_mul,one_mul]
    omega
  · rw [hs,show total m (A i)+((p:ℤ)-1)*total m (A j)-p*total m (A j) =
        total m (A i)-total m (A j) by ring]
    exact ht'.1

theorem periodic_lift (hp : 0 < p) (a : ℕ → ℤ)
    (hl : ∀ i, i < p → Periodic p m (slices p (p*m) 1 a i)) :
    Periodic p (p*m) a := by
  intro i hi j hj hij
  have hpi : i%p < p := Nat.mod_lt _ hp
  have hmod : i%p = j%p := hij.of_mul_right m
  have hid : i/p ≡ j/p [MOD m] := by
    apply Nat.ModEq.mul_left_cancel' hp.ne'
    apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl (i%p))
    rw [Nat.mod_add_div,hmod,Nat.mod_add_div]
    exact hij
  have hdiv (x : ℕ) (hx : x < p*(p*m)) : x/p < p*m :=
    (Nat.div_lt_iff_lt_mul hp).mpr (by rw [mul_comm];exact hx)
  have heq := hl _ hpi _ (hdiv i hi) _ (hdiv j hj) hid
  unfold slices posAt at heq
  rw [one_mul,Nat.mod_add_div,Nat.mod_eq_of_lt hi,hmod,Nat.mod_add_div,Nat.mod_eq_of_lt hj] at heq
  exact heq

end A60.Grid
end

noncomputable section
namespace A60.Grid
open Polynomial Finset
variable {p m k : ℕ} {z : ℂ}

theorem Outlier.extend {w v : ℕ} {s r : ℤ} (h : Outlier p m w s) (hd : (p:ℤ) ∣ r)
    (hr : r.natAbs ≤ v) : Outlier p (p*m) (w+v) (s+r) := by
  obtain ⟨l,x,hp,hld,hl,hw,he⟩ := h
  obtain ⟨y,rfl⟩ := hd
  refine ⟨l,x+y,hp,dvd_mul_of_dvd_right hld p,hl,?_,?_⟩
  · rw [Int.natAbs_mul,Int.natAbs_natCast] at hr
    have h1 := Nat.mul_le_mul_left (p-2) (Int.natAbs_add_le x y)
    have h2 := Nat.mul_le_mul_right y.natAbs (Nat.sub_le p 2)
    rw [mul_add] at h1
    omega
  · rw [show s+p*y-p*(x+y) = s-p*x by ring,he]

theorem repeated_rule (hp : Nat.Prime p) (hm : 0 < m)
    (hl : Restricted p m) : Restricted p (p*m) := by
  intro z hz a hw he
  have hpm := Nat.mul_pos hp.pos hm
  have hsubs (q : ℕ) (_hq : q.Prime) (h : q ∣ p) : q ∣ p*m := dvd_mul_of_dvd_left h m
  have he₁ := eval_slices hp.pos hpm (Nat.coprime_one_right p) hz a
  simp only [pow_one] at he₁
  rw [he₁,residue_iff hp.pos hpm hsubs hz] at he
  rw [weight_slices hp.pos hpm (Nat.coprime_one_right p)] at hw
  let A := slices p (p*m) 1 a
  have ht (i) (hi : i < p) :
      Periodic p m (A i) ∨ Outlier p m (weight (p*m) (A i)) (total (p*m) (A i)) := by
    have hle := single_le_sum (f := fun b => weight (p*m) (A b))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
    exact hl (hz.pow (Nat.mul_pos hp.pos hpm) rfl) _ (hle.trans hw) (he _ hi)
  by_cases hg : ∀ i, i < p → Periodic p m (A i)
  · exact Or.inl (periodic_lift hp.pos a hg)
  right
  push Not at hg
  obtain ⟨i,hi,hi'⟩ := hg
  have hx := (ht i hi).resolve_left hi'
  have hwi : 11 ≤ weight (p*m) (A i) := by
    obtain ⟨_,_,_,_,_,_,_⟩ := hx
    omega
  have hdiv : (p:ℤ) ∣ ∑ j ∈ (range p).erase i, total (p*m) (A j) := by
    apply dvd_sum
    intro j hj
    obtain ⟨hji,hj⟩ := mem_erase.mp hj
    rcases ht j (mem_range.mp hj) with h | ⟨_,_,_,_,_,hw',_⟩
    · exact periodic_dvd h
    · have hle := pair_budget (fun j => weight (p*m) (A j)) hw (mem_range.mp hj) hi hji
      omega
  have ht' : (∑ j ∈ (range p).erase i, total (p*m) (A j)).natAbs ≤
      ∑ j ∈ (range p).erase i, weight (p*m) (A j) := by
    generalize (range p).erase i = R
    induction R using Finset.induction_on with
    | empty => simp
    | @insert b R hb ih =>
      rw [sum_insert hb,sum_insert hb]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (total_le _ _) ih)
  rw [weight_slices hp.pos hpm (Nat.coprime_one_right p),
    total_slices hp.pos hpm (Nat.coprime_one_right p),
    ← add_sum_erase _ _ (mem_range.mpr hi),← add_sum_erase (range p)
      (fun i => total (p*m) (slices p (p*m) 1 a i)) (mem_range.mpr hi)]
  exact hx.extend hdiv ht'

def Alone (p m : ℕ) := ∀ q, Nat.Prime q → q ∣ m → q = p ∨ 11 ≤ q

theorem restricted_rule (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hm : 0 < m)
    (hf : Alone p m) : Restricted p m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hd : p ∣ m
    · have hn := Nat.div_pos (Nat.le_of_dvd hm hd) hp.pos
      have hh : Restricted p (m/p) := ih (m/p) (Nat.div_lt_self hm hp.one_lt) hn
        (fun l hl h => hf l hl (dvd_trans h (Nat.div_dvd_of_dvd hd)))
      have h : Restricted p (p*(m/p)) := repeated_rule hp hn hh
      rw [Nat.mul_div_cancel' hd] at h
      exact h
    · refine separated_rule hp hp3 hm (hp.coprime_iff_not_dvd.mpr hd) (exact_rule hm ?_)
      intro l hl h
      exact (hf l hl h).resolve_left (by rintro rfl; contradiction)

end A60.Grid
end

noncomputable section
namespace A60.Grid
open Polynomial Finset
variable {p m k : ℕ} {z : ℂ}

theorem outlier_values {w : ℕ} {x : ℤ} (hp : p = 3 ∨ p = 5 ∨ p = 7)
    (hw : w ≤ 20) (hc : x = 0 ∨ x = 4 ∨ x = -4) (h : Outlier p m w x) :
    16 ≤ w ∧ x ≠ 0 ∧ (11 ∣ m ∨ (p = 3 ∧ 13 ∣ m)) := by
  obtain ⟨l,y,hl,hd,hl',hb,he⟩ := h
  have hl'' : l ≤ 20 := by omega
  have hv : l = 11 ∨ l = 13 ∨ l = 17 ∨ l = 19 := by
    interval_cases l <;> first | decide | norm_num at hl
  rcases hp with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl|rfl <;> norm_num at hb he <;> omega

theorem outlier_even {w : ℕ} {x : ℤ} (hp : p = 5 ∨ p = 7)
    (hw : w ≤ 20) (heven : w % 2 = 0) (ht : (w:ℤ)%2 = x%2) (h : Outlier p m w x) :
    (11 ∣ m ∨ 13 ∣ m ∨ (p = 5 ∧ 17 ∣ m)) := by
  obtain ⟨l,y,hl,hd,hl',hb,he⟩ := h
  have hl'' : l ≤ 20 := by omega
  have hv : l = 11 ∨ l = 13 ∨ l = 17 ∨ l = 19 := by
    interval_cases l <;> first | decide | norm_num at hl
  rcases hp with rfl|rfl <;> rcases hv with rfl|rfl|rfl|rfl <;> norm_num at hb he <;> omega

end A60.Grid
end

noncomputable section
namespace A60.Words
open Grid Finset
variable {m N k p : ℕ}

theorem mirror_total (v : V (Fin m)) : total (2*m+1) (mirror v) = 2*charge v := by
  rw [total,sum_odd_range]
  simp only [mirror_first,mirror_last,show mirror v 0 = 0 by simp [mirror],
    zero_add,sum_add_distrib,charge]
  rw [two_mul]

theorem odd_residue (he : N%2 = 0) (hn : N+1 = p*k)
    (hp : p = 3 ∨ p = 5 ∨ p = 7) (hf : Alone p k) (v : V (Fin (N/2)))
    (hw : Words.weight v ≤ 10) (hz : freq (Checks.oddList N) v = 0) :
    Periodic p k (mirror v) ∨ Outlier p k (2*Words.weight v) (2*charge v) := by
  have hk : 0 < k := by by_contra! h;rw [show k = 0 by omega,mul_zero] at hn;omega
  have hp' : Nat.Prime p := by rcases hp with rfl|rfl|rfl <;> decide
  have hr : IsPrimitiveRoot (zeta N ^ 2) (N+1) := (primitive_zeta N).pow (by omega) rfl
  have hw' : Grid.weight (N+1) (mirror v) = 2*Words.weight v := by
    rw [show N+1 = 2*(N/2)+1 by omega,mirror_weight]
  have ht : total (N+1) (mirror v) = 2*charge v := by
    rw [show N+1 = 2*(N/2)+1 by omega,mirror_total]
  have h := odd_eval he v
  rw [hz, Complex.ofReal_zero] at h
  rw [hn] at hr hw' ht h
  have hh := restricted_rule hp' (by omega) hk hf hr _ (by rw [hw'];omega) h
  rw [hw',ht] at hh
  exact hh

theorem odd_periodic (he : N%2 = 0) (hn : N+1 = p*k)
    (hp : p = 3 ∨ p = 5 ∨ p = 7) (hf : Alone p k) (v : V (Fin (N/2)))
    (hw : Words.weight v ≤ 10) (hz : freq (Checks.oddList N) v = 0)
    (ht : Words.weight v ≤ 4 ∨ Accept true (charge v) ∧
      (charge v = 0 ∨ ¬(11 ∣ k ∨ (p = 3 ∧ 13 ∣ k)))) :
    Periodic p k (mirror v) := by
  rcases odd_residue he hn hp hf _ hw hz with h|h
  · exact h
  · exfalso
    rcases ht with ht|⟨ha,ht⟩
    · obtain ⟨_,_,_,_,_,_,_⟩ := h
      omega
    · have h' := ha rfl
      obtain ⟨_,hne,hd⟩ := outlier_values hp (by omega) (by omega) h
      omega

end A60.Words
end

noncomputable section
namespace A60.Triples
open Words Finset
variable {N m t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S} {e : Layout m t}

theorem free_four (h : ∀ v, weight v ≤ 4 → freq w v = 0 → ∃ f, v = fill e f) :
    FreeFour w 0 := by
  intro v hv hc hz
  obtain ⟨f,rfl⟩ := h _ hv hz
  rw [fill_weight] at hv
  have hp := hc rfl
  rw [fill_charge] at hp
  have := wt_parity f
  rw [weight_eq_zero.mp (show weight f = 0 by omega),fill_zero]

theorem charge_cover (h : ∀ v, weight v ≤ 10 → Accept true (charge v) → freq w v = 0 →
    ∃ f, v = fill e f) (hl : ∀ i, freq w (line e i) = 0) :
    Covers w (relations e) true := by
  intro v hv hc
  simp only [relations,mem_insert,mem_image,pairs,mem_filter,mem_univ,true_and]
  constructor
  · rintro (rfl|⟨⟨x,y⟩,_,rfl⟩)
    · simp
    · simp [rel,hl]
  · intro hz
    obtain ⟨f,rfl⟩ := h v hv hc hz
    rw [fill_weight] at hv
    have hp := hc rfl
    rw [fill_charge] at hp
    rcases balanced f (by omega) (by omega) with rfl|⟨i,j,hij,rfl⟩
    · exact Or.inl (fill_zero e)
    · exact Or.inr ⟨(i,j),hij,(fill_sub e _ _).symm⟩

open Multiplier

theorem checked (hf : FreeFour w 0) (hc : Covers w (relations e) true)
    (hm : m = 3*t+1) (hn : N = 2*m) (ht : t = 1 ∨ 4 ≤ t) :
    RationalChecks (request w : Test m 0 → _) (requested (Checks.goal N) 0 0)
      (oddSeed w).asRecipe ((N:ℚ)*(oddScale m-offset t)) := by
  obtain ⟨hp,hs⟩ := reserve t ht
  have hm' : (m:ℚ) = 3*t+1 := by exact_mod_cast hm
  have hn' : (N:ℚ) = 2*m := by exact_mod_cast hn
  apply hf.checks (by decide) _ _ _ (mul_pos (by exact_mod_cast (show 0 < N by omega)) (by
    rw [hm']; exact hp))
  simp only [test_error hc hm (by omega : 0 < N)]
  rw [mass hc hm,lower_total (fun i j => penalty (offset t) (tag e i) (tag e j))
    (fun i j => penalty_symm _ _ _),penalty_total,hn',hm']
  exact hs


theorem extended_valid (hn : N = 6*t+2) (ht : 4 ≤ t)
    (hf : Grid.Alone 3 (2*t+1)) (hd : ¬11 ∣ 2*t+1) (hd' : ¬13 ∣ 2*t+1) :
    Checks.Valid N := by
  have hm : N/2 = 3*t+1 := by omega
  let e := labels hm
  have ha (v : V (Fin (N/2))) (hw : weight v ≤ 10) (hz : freq (Checks.oddList N) v = 0)
      (hv : weight v ≤ 4 ∨ Accept true (charge v)) : ∃ f, v = fill e f := by
    refine periodic_fill hm v (odd_periodic (by omega) (by omega : N+1 = 3*(2*t+1))
      (Or.inl rfl) hf _ hw hz ?_)
    exact hv.imp_right fun hc => ⟨hc,Or.inr (by omega)⟩
  have h4 := free_four (e := e) (w := Checks.oddList N)
    (fun v hw hz => ha v (by omega) hz (Or.inl hw))
  have hc := charge_cover (e := e) (w := Checks.oddList N)
    (fun v hw hc hz => ha v hw hz (Or.inr hc)) (labels_lines hn hm)
  rw [Checks.Valid,dif_neg (by omega)]
  unfold Checks.Odd Checks.oddWeight
  rw [if_neg (by omega),dif_neg (by omega)]
  exact ⟨_,checked h4 hc hm (by omega) (Or.inr ht)⟩

theorem path50 : SmallLaw 50 := by
  apply UniformLaw.compress
  apply Checks.uniform_of_valid
  apply extended_valid (t := 8) rfl (by decide) _ (by decide) (by decide)
  intro l hl hd
  have hh := (Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 17)).mp hd
  exact Or.inr (by omega)

end A60.Triples
end
