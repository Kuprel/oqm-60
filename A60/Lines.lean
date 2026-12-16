import A60.Triples

/-! Periodic integer relations for a single small prime and arbitrary prime powers. -/

noncomputable section
namespace A60.Grid
open Polynomial Finset
variable {p m k : ℕ} {z : ℂ}

def Periodic (p m : ℕ) (a : ℕ → ℤ) : Prop :=
  ∀ i, i < p*m → ∀ j, j < p*m → i ≡ j [MOD m] → a i = a j

def Lines (p m : ℕ) : Prop :=
  ∀ {z : ℂ}, IsPrimitiveRoot z (p*m) → ∀ a, weight (p*m) a ≤ 20 →
    aeval z (row (p*m) a) = 0 → Periodic p m a

theorem pair_budget (w : ℕ → ℕ) (hw : (∑ i ∈ range p, w i) ≤ 20)
    {i j : ℕ} (hi : i < p) (hj : j < p) (hne : i ≠ j) : w i + w j ≤ 20 := by
  have hs := sum_erase_add (range p) w (mem_range.mpr hj)
  have hl := single_le_sum (f := w) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨hne,mem_range.mpr hi⟩ : i ∈ (range p).erase j)
  omega

theorem mod_slice (p m i j : ℕ) : posAt p m m i j ≡ p*j [MOD m] := by
  unfold posAt Nat.ModEq
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_left _ _),Nat.mul_add_mod]

theorem lines_distinct (hp : p.Prime) (hm : 0 < m) (hc : p.Coprime m)
    (hl : LargeRule m 21) : Lines p m := by
  intro z hz a hw he i hi j hj hij
  have hr : IsPrimitiveRoot (z^p) m := hz.pow (Nat.mul_pos hp.pos hm) rfl
  rw [eval_slices hp.pos hm hc hz,slice_iff hp hm hc hz] at he
  rw [weight_slices hp.pos hm hc] at hw
  have index (x) (hx : x < p*m) :
      ∃ b c, b < p ∧ c < m ∧ posAt p m m b c = x := by
    have hx' := mem_range.mpr hx
    rw [← index_image hp.pos hm hc] at hx'
    obtain ⟨⟨b,c⟩,h,rfl⟩ := mem_image.mp hx'
    exact ⟨b,c,mem_range.mp (mem_product.mp h).1,mem_range.mp (mem_product.mp h).2,rfl⟩
  obtain ⟨b,c,hb,hc',rfl⟩ := index i hi
  obtain ⟨d,f,hd,hf,rfl⟩ := index j hj
  have hcf := (mod_slice p m b c).symm.trans (hij.trans (mod_slice p m d f))
  have eq := (hcf.cancel_left_of_coprime hc.symm).eq_of_lt_of_lt hc' hf
  subst f
  by_cases hbd : b = d
  · rw [hbd]
  have hle := pair_budget _ hw hb hd hbd
  exact equal_rows hl hr _ _ hle (by omega) ((he b hb).trans (he d hd).symm) c hc'

end A60.Grid
end

noncomputable section
namespace A60.Grid
open Polynomial Finset
variable {p m k : ℕ} {z : ℂ}

theorem lines_repeated (hp : p.Prime) (hm : 0 < m)
    (hl : Lines p m) : Lines p (p*m) := by
  intro z hz a hw he i hi j hj hij
  have hpm := Nat.mul_pos hp.pos hm
  have hsubs (q : ℕ) (_hq : q.Prime) (h : q ∣ p) : q ∣ p*m := dvd_mul_of_dvd_left h m
  have he₁ := eval_slices hp.pos hpm (Nat.coprime_one_right p) hz a
  simp only [pow_one] at he₁
  rw [he₁,residue_iff hp.pos hpm hsubs hz] at he
  rw [weight_slices hp.pos hpm (Nat.coprime_one_right p)] at hw
  have hpi : i%p < p := Nat.mod_lt _ hp.pos
  have hmod : i%p = j%p := hij.of_mul_right m
  have hle := single_le_sum (f := fun b => weight (p*m) (slices p (p*m) 1 a b))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hpi)
  have hid : i/p ≡ j/p [MOD m] := by
    apply Nat.ModEq.mul_left_cancel' hp.ne_zero
    apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl (i%p))
    rw [Nat.mod_add_div, hmod,Nat.mod_add_div]
    exact hij
  have hdiv (x : ℕ) (hx : x < p*(p*m)) : x/p < p*m :=
    (Nat.div_lt_iff_lt_mul hp.pos).mpr (by rw [mul_comm]; exact hx)
  have heq := hl (hz.pow (Nat.mul_pos hp.pos hpm) rfl) _ (hle.trans hw) (he _ hpi)
    _ (hdiv i hi) _ (hdiv j hj) hid
  unfold slices posAt at heq
  rw [one_mul,Nat.mod_add_div,Nat.mod_eq_of_lt hi,hmod,Nat.mod_add_div,Nat.mod_eq_of_lt hj] at heq
  exact heq

def Isolated (p m : ℕ) : Prop := ∀ l, Nat.Prime l → l ∣ m → l = p ∨ 21 ≤ l

theorem lines_rule (hp : p.Prime) (hm : 0 < m) (hf : Isolated p m) : Lines p m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hd : p ∣ m
    · have hn := Nat.div_pos (Nat.le_of_dvd hm hd) hp.pos
      have hh : Lines p (m/p) := ih (m/p) (Nat.div_lt_self hm hp.one_lt) hn
        (fun l hl h => hf l hl (dvd_trans h (Nat.div_dvd_of_dvd hd)))
      have h : Lines p (p*(m/p)) := lines_repeated hp hn hh
      rw [Nat.mul_div_cancel' hd] at h
      exact h
    · refine lines_distinct hp hm (hp.coprime_iff_not_dvd.mpr hd) ?_
      apply large_rule hm (by decide)
      intro l hl h
      exact (hf l hl h).resolve_left (by rintro rfl; contradiction)

end A60.Grid
end

noncomputable section
namespace A60.Triples
open Words Finset
variable {t m N : ℕ}

def label (hm : m = 3*t+1) : Slot t → Fin m
  | none => ⟨2*t, by omega⟩
  | some (i,r) => ⟨if r.val = 0 then i.val else if r.val = 1 then 2*t-1-i.val
                   else 2*t+1+i.val,by split_ifs <;> omega⟩

theorem label_bijective (hm : m = 3*t+1) : Function.Bijective (label hm) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro (_|⟨i,r⟩) (_|⟨j,s⟩) h
    · rfl
    · simp only [label,Fin.mk.injEq] at h; split_ifs at h <;> omega
    · simp only [label,Fin.mk.injEq] at h; split_ifs at h <;> omega
    · simp only [label,Fin.mk.injEq] at h
      simp only [Option.some.injEq, Prod.mk.injEq,Fin.ext_iff]
      split_ifs at h <;> omega
  · simp [Slot,hm,mul_comm]

def labels (hm : m = 3*t+1) : Layout m t :=
  Equiv.ofBijective _ (label_bijective hm)

theorem periodic_fill (hm : m = 3*t+1) (v : V (Fin m))
    (hp : Grid.Periodic 3 (2*t+1) (mirror v)) : ∃ h, v = fill (labels hm) h := by
  let e := labels hm
  refine ⟨fun x => v (e (some (x,0))),?_⟩
  ext i
  obtain ⟨u,rfl⟩ := e.surjective i
  cases u with
  | none =>
    rw [fill_free,← mirror_first v]
    have he : (e none).val = 2*t := rfl
    rw [he,hp _ (by omega) 0 (by omega) (by simp [Nat.ModEq])]
    simp [mirror]
  | some p =>
    obtain ⟨x,r⟩ := p
    rw [fill_at]
    have h0 : (e (some (x,0))).val = x.val := rfl
    fin_cases r
    · rfl
    · rw [← mirror_last v, ← mirror_first v (e (some (x,0))),h0]
      have h1 : (e (some (x,1))).val = 2*t-1-x.val := rfl
      change mirror v (2*m-(e (some (x,1))).val) = _
      rw [h1,show 2*m-(2*t-1-x.val) = x.val+1+2*(2*t+1) by omega]
      exact hp _ (by omega) _ (by omega) (by simp [Nat.ModEq])
    · rw [← mirror_first v, ← mirror_first v (e (some (x,0))),h0]
      have h2 : (e (some (x,2))).val = 2*t+1+x.val := rfl
      change mirror v ((e (some (x,2))).val+1) = _
      rw [h2,show 2*t+1+x.val+1 = x.val+1+(2*t+1) by omega]
      exact hp _ (by omega) _ (by omega) (by simp [Nat.ModEq])

end A60.Triples
end

noncomputable section
namespace A60.Triples
open Words Finset
variable {t m N : ℕ}

theorem freq_line {S : AddSubgroup ℝ} (e : Layout m t) (w : Fin m → Tone N S) (x : Fin t) :
    freq w (line e x) = ∑ r, (w (e (some (x,r)))).freq := by
  unfold freq
  rw [← e.sum_comp,Fintype.sum_option,Fintype.sum_prod_type]
  simp only [line_apply,tag_free,tag_at,reduceCtorEq,Option.some.injEq,if_false,
    Int.cast_zero,zero_mul,zero_add]
  rw [sum_eq_single_of_mem x (mem_univ x)]
  · simp
  · intro y _ hy
    simp [hy]

theorem labels_lines (hn : N = 6*t+2) (hm : N/2 = 3*t+1) (x : Fin t) :
    freq (Checks.oddList N) (line (labels hm) x) = 0 := by
  let e := labels hm
  let z := zeta N ^ 2
  let k := 2*t+1
  have he : N%2 = 0 := by omega
  have hr : IsPrimitiveRoot z (N+1) := (primitive_zeta N).pow (by omega) rfl
  have hz : IsPrimitiveRoot (z^k) 3 := hr.pow (by omega) (by dsimp [k];omega)
  have hg := hz.geom_sum_eq_zero (by decide)
  rw [show 3 = 2+1 by decide,sum_range_succ,sum_range_succ,sum_range_one,pow_zero,pow_one] at hg
  rw [freq_line,Fin.sum_univ_three]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add, Complex.ofReal_zero,odd_label he]
  have h0 : (e (some (x,0))).val = x.val := rfl
  have h1 : (e (some (x,1))).val = 2*t-1-x.val := rfl
  have h2 : (e (some (x,2))).val = 2*t+1+x.val := rfl
  rw [h0,h1,h2]
  let a := x.val+1
  let b := 2*t-1-x.val+1
  have he1 : N-x.val = b+k*2 := by dsimp [b,k]; omega
  have he2 : N-(2*t-1-x.val) = a+k*2 := by dsimp [a,k]; omega
  have he3 : 2*t+1+x.val+1 = a+k := by dsimp [a,k]; omega
  have he4 : N-(2*t+1+x.val) = b+k := by dsimp [b,k]; omega
  rw [he1,he2,he3,he4,pow_add _ b,pow_add _ a,pow_add _ a,pow_add _ b,pow_mul]
  change z^a + z^b*(z^k)^2 + (z^b + z^a*(z^k)^2) + (z^a*z^k+z^b*z^k) = 0
  linear_combination (z^a + z^b) * hg

end A60.Triples
end

noncomputable section
namespace A60.Triples
open Words Finset
variable {t m N : ℕ}

theorem periodic_odd {p k : ℕ} (he : N%2 = 0) (hn : N+1 = p*k)
    (hl : Grid.Lines p k) (v : V (Fin (N/2))) (hw : weight v ≤ 10)
    (hz : freq (Checks.oddList N) v = 0) : Grid.Periodic p k (mirror v) := by
  have hr : IsPrimitiveRoot (zeta N ^ 2) (N+1) := (primitive_zeta N).pow (by omega) rfl
  have hw' : Grid.weight (N+1) (mirror v) = 2*weight v := by
    rw [show N+1 = 2*(N/2)+1 by omega,mirror_weight]
  have h := odd_eval he v
  rw [hz, Complex.ofReal_zero] at h
  rw [hn] at hr hw' h
  exact hl hr _ (by omega) h

theorem triples_valid (hn : N = 6*t+2) (ht : 0 < t) (hf : Grid.Isolated 3 (2*t+1)) :
    Checks.Valid N := by
  have ht' : t = 1 ∨ 4 ≤ t := by
    by_contra! h
    rcases (by omega : t = 2 ∨ t = 3) with rfl|rfl
    · have := hf 5 (by decide) (by decide); omega
    · have := hf 7 (by decide) (by decide); omega
  have h33 : N ≠ 32 := by
    intro he
    have := hf 11 (by decide) (by omega)
    omega
  have hm : N/2 = 3*t+1 := by omega
  refine pure_valid (labels hm) hn ht' ⟨?_,labels_lines hn hm⟩ h33
  intro v hw hz
  exact periodic_fill hm v (periodic_odd (by omega) (by omega : N+1 = 3*(2*t+1))
    (Grid.lines_rule (by decide) (by omega) hf) v hw hz)

theorem triples_law (hn : N = 6*t+2) (ht : 0 < t) (hf : Grid.Isolated 3 (2*t+1)) :
    SmallLaw N := (Checks.uniform_of_valid (triples_valid hn ht hf)).compress

theorem path68 : SmallLaw 68 := by
  apply triples_law (t := 11) rfl (by decide)
  intro l hl h
  have := hl.two_le
  rcases (Nat.dvd_prime (by decide : Nat.Prime 23)).mp h with h|h <;> omega

theorem path80 : SmallLaw 80 := by
  apply triples_law (t := 13) rfl (by decide)
  intro l hl h
  have h' := hl.dvd_of_dvd_pow (show l ∣ 3^3 from h)
  exact Or.inl ((Nat.prime_dvd_prime_iff_eq hl (by decide)).mp h')

end A60.Triples
end

noncomputable section
namespace A60.Grid
open Polynomial Finset
variable {p m k : ℕ} {z : ℂ}

theorem rep_weight (a : ℕ → ℤ) (h : Periodic p m a) :
    weight (p*m) a = p * weight m a := by
  suffices hs : ∀ b ≤ p, weight (b*m) a = b*weight m a from hs p le_rfl
  intro b hb
  induction b with
  | zero => simp [weight]
  | succ b ih =>
    have hl : (b+1)*m ≤ p*m := Nat.mul_le_mul_right _ hb
    rw [Nat.succ_mul, weight,sum_range_add,Nat.succ_mul]
    change weight (b*m) a + _ = _
    rw [ih (by omega)]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have he := h (b*m+j) (by rw [Nat.succ_mul] at hl;omega) j
      (by rw [Nat.succ_mul] at hl;omega) (by simp [Nat.ModEq])
    rw [he]

end A60.Grid
namespace A60
open Words Finset
variable {N : ℕ}

theorem wt_parity {m : ℕ} (v : V (Fin m)) : (weight v : ℤ) % 2 = charge v % 2 := by
  unfold weight charge
  rw [Nat.cast_sum]
  suffices heq : ∀ s : Finset (Fin m), (∑ i ∈ s, ((v i).natAbs:ℤ)) % 2 =
      (∑ i ∈ s, v i) % 2 from heq univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi]; omega

theorem seven_valid {m : ℕ} (hn : N+1 = 7*m) (he : N%2 = 0) (hf : Grid.Isolated 7 m) :
    Checks.Valid N := by
  apply odd_sparse_valid he (by omega) (by omega)
  intro v hw hc hz
  have hp := Triples.periodic_odd he hn (Grid.lines_rule (by decide) (by omega) hf) v hw hz
  have hd := Grid.rep_weight _ hp
  rw [← hn,show N+1 = 2*(N/2)+1 by omega,mirror_weight] at hd
  have := wt_parity v
  exact weight_eq_zero.mp (by omega)

theorem seven_law {m : ℕ} (hn : N+1 = 7*m) (he : N%2 = 0) (hf : Grid.Isolated 7 m) :
    SmallLaw N := (Checks.uniform_of_valid (seven_valid hn he hf)).compress

theorem path48 : SmallLaw 48 := by
  apply seven_law (m := 7) rfl (by decide)
  intro l hl hd
  exact Or.inl ((Nat.prime_dvd_prime_iff_eq hl (by decide)).mp hd)

end A60
end
