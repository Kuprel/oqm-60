import A60.Sampling

/-! Keeping track of which additive subgroup can carry the frequencies of
    a polynomial lets one handle the two parity classes separately. -/
noncomputable section
namespace A60

open Real

theorem HasCT.unique {f : ℝ → ℝ} {a b : ℝ} (h₁ : HasCT f a) (h₂ : HasCT f b) : a = b := by
  classical
  obtain ⟨s, hs⟩ := h₁
  obtain ⟨r, hr⟩ := h₂
  obtain ⟨n, hn, t, _, h⟩ := half_period_rule (s ∪ r)
  have hz (w) (hw : w ∈ s ∪ r) (hne : w ≠ 0) : (∑ i, cos (w*t i)) = 0 := by
    simpa using h w hw hne 0
  apply mul_left_cancel₀ (show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne')
  exact (hs n t fun w hw => hz w (Finset.mem_union_left _ hw)).symm.trans
    (hr n t fun w hw => hz w (Finset.mem_union_right _ hw))

inductive CosPoly (S : AddSubgroup ℝ) : (ℝ → ℝ) → Prop where
  | wave {w : ℝ} (h : w ∈ S) : CosPoly S (fun t => cos (w*t))
  | add {f g : ℝ → ℝ} (hf : CosPoly S f) (hg : CosPoly S g) :
      CosPoly S (fun t => f t + g t)
  | scale (a : ℝ) {f : ℝ → ℝ} (hf : CosPoly S f) : CosPoly S (fun t => a * f t)

namespace CosPoly

variable {S R : AddSubgroup ℝ} {f g : ℝ → ℝ}

theorem const (S : AddSubgroup ℝ) (a : ℝ) : CosPoly S (fun _ => a) := by
  simpa using (CosPoly.wave S.zero_mem).scale a

theorem sub (hf : CosPoly S f) (hg : CosPoly S g) : CosPoly S (fun t => f t - g t) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ) (h : ∀ i ∈ s, CosPoly S (F i)) :
    CosPoly S (fun t => ∑ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const S 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem product_waves (u v t : ℝ) :
    cos (u*t) * cos (v*t) = 1/2 * (cos ((u+v)*t) + cos ((u-v)*t)) := by
  rw [add_mul, sub_mul, cos_add, cos_sub]
  ring

theorem mul (hf : CosPoly S f) (hg : CosPoly S g) : CosPoly S (fun t => f t * g t) := by
  induction hf with
  | @wave u hu =>
    induction hg with
    | @wave v hv =>
      simp_rw [product_waves]
      exact ((wave (S.add_mem hu hv)).add (wave (S.sub_mem hu hv))).scale _
    | add _ _ a b => simpa only [mul_add] using a.add b
    | scale c _ a => simpa only [mul_left_comm] using a.scale c
  | add _ _ a b => simpa only [add_mul] using a.add b
  | scale c _ a => simpa only [mul_assoc] using a.scale c

theorem shifted (hf : CosPoly S f) (u : ℝ) :
    ∃ a, HasCT (fun t => f t * cos (u*t)) a := by
  induction hf with
  | wave h => exact ⟨_, HasCT.pair _ _⟩
  | add _ _ a b =>
    obtain ⟨x,hx⟩ := a
    obtain ⟨y,hy⟩ := b
    exact ⟨x+y, by simpa only [add_mul] using hx.add hy⟩
  | scale c _ a =>
    obtain ⟨x,hx⟩ := a
    exact ⟨c*x, by simpa only [mul_assoc] using hx.scale c⟩

def atom (w : ℝ) : ℝ := if w = 0 then 1 else 0

private theorem atom_add (h : Disjoint S R) {u v : ℝ} (hu : u ∈ S) (hv : v ∈ R) :
    atom (u+v) = atom u * atom v := by
  by_cases a : u = 0
  · simp [a, atom]
  have hn : u + v ≠ 0 := by
    intro he
    apply a
    apply AddSubgroup.disjoint_def.mp h hu
    rw [eq_neg_of_add_eq_zero_left he]
    exact R.neg_mem hv
  simp [hn,a,atom]

theorem product_ct (h : Disjoint S R) {u v p q : ℝ} (hu : u ∈ S) (hv : v ∈ R)
    (hp : p ∈ S) (hq : q ∈ R) :
    HasCT (fun t => cos (p*t) * cos (q*t) * cos ((u+v)*t))
      (((atom (p+u)+atom (p-u))/2) * ((atom (q+v)+atom (q-v))/2)) := by
  have he := ((HasCT.pair (p+q) (u+v)).add (HasCT.pair (p-q) (u+v))).scale (1/2)
  change HasCT _ ((1/2)*((atom (p+q+(u+v))+atom (p+q-(u+v)))/2 +
    (atom (p-q+(u+v))+atom (p-q-(u+v)))/2)) at he
  have hneg (x : ℝ) : atom (-x) = atom x := by simp [atom]
  rw [show p+q+(u+v) = (p+u)+(q+v) by ring,
      show p+q-(u+v) = (p-u)+(q-v) by ring,
      show p-q+(u+v) = (p+u)+(-(q-v)) by ring,
      show p-q-(u+v) = (p-u)+(-(q+v)) by ring,
      atom_add h (S.add_mem hp hu) (R.add_mem hq hv),
      atom_add h (S.sub_mem hp hu) (R.sub_mem hq hv),
      atom_add h (S.add_mem hp hu) (R.neg_mem (R.sub_mem hq hv)),
      atom_add h (S.sub_mem hp hu) (R.neg_mem (R.add_mem hq hv)), hneg, hneg] at he
  convert he using 1
  · funext t
    rw [product_waves p q]
    ring
  · ring

end CosPoly
end A60

end

noncomputable section
namespace A60.CosPoly
open Real
variable {S R : AddSubgroup ℝ} {f g : ℝ → ℝ} {u v x y : ℝ}

/-- Exact separation of the two parity classes, including shifted moments. -/
theorem factor (h : Disjoint S R) (hu : u ∈ S) (hv : v ∈ R)
    (hf : CosPoly S f) (hg : CosPoly R g)
    (hx : HasCT (fun t => f t * cos (u*t)) x)
    (hy : HasCT (fun t => g t * cos (v*t)) y) :
    HasCT (fun t => f t * g t * cos ((u+v)*t)) (x*y) := by
  induction hf generalizing x with
  | @wave p hp =>
    have ex := hx.unique (HasCT.pair p u)
    subst x
    induction hg generalizing y with
    | @wave q hq =>
      have ey := hy.unique (HasCT.pair q v)
      subst y
      exact product_ct h hu hv hp hq
    | @add g₁ g₂ hg₁ hg₂ ha hb =>
      obtain ⟨a, ea⟩ := hg₁.shifted v
      obtain ⟨b, eb⟩ := hg₂.shifted v
      have ey : y = a+b := hy.unique (by simpa only [add_mul] using ea.add eb)
      rw [ey]
      simpa only [mul_add, add_mul] using (ha ea).add (hb eb)
    | @scale c g₁ hg₁ ha =>
      obtain ⟨a, ea⟩ := hg₁.shifted v
      have ey : y = c*a := hy.unique (by simpa only [mul_assoc] using ea.scale c)
      rw [ey]
      convert (ha ea).scale c using 1
      · funext t
        ring
      · ring
  | @add f₁ f₂ hf₁ hf₂ ha hb =>
    obtain ⟨a, ea⟩ := hf₁.shifted u
    obtain ⟨b, eb⟩ := hf₂.shifted u
    have ex : x = a+b := hx.unique (by simpa only [add_mul] using ea.add eb)
    rw [ex]
    simpa only [add_mul] using (ha ea).add (hb eb)
  | @scale c f₁ hf₁ ha =>
    obtain ⟨a, ea⟩ := hf₁.shifted u
    have ex : x = c*a := hx.unique (by simpa only [mul_assoc] using ea.scale c)
    rw [ex]
    simpa only [mul_assoc] using (ha ea).scale c

end A60.CosPoly

end

/-! Correction of a finite cosine table by a positive trigonometric polynomial.
The index set takes a single representative of each opposite pair. -/
noncomputable section
namespace A60

variable {ι : Type*} [Fintype ι]

theorem correction_in {S : AddSubgroup ℝ} (w : ι → ℝ) (hinj : Function.Injective w)
    (hn : ∀ i, w i ≠ 0) (hopp : ∀ i j, w i + w j ≠ 0)
    (F : ℝ → ℝ) (M T : ℝ) (H u : ι → ℝ)
    (hf : ∀ t, 0 ≤ F t) (hm : HasCT F M)
    (hh : ∀ i, HasCT (fun t => F t * Real.cos (w i*t)) (H i))
    (hpoly : CosPoly S F) (hw : ∀ i, w i ∈ S)
    (hslack : M + ∑ i, 2 * |H i - T * u i| < T) :
    ∃ W : ℝ → ℝ, CosPoly S W ∧ (∀ t, 0 < W t) ∧ HasCT W T ∧
      ∀ i, HasCT (fun t => W t * Real.cos (w i*t)) (T * u i) := by
  classical
  let e := fun i => H i - T * u i
  let f := fun i t => (2 * e i) * Real.cos (w i*t)
  let W := fun t => F t + (T-M) - ∑ i, f i t
  have hc (i : ι) : HasCT (fun t => Real.cos (w i*t)) 0 := by
    simpa [hn i] using HasCT.cosine (w i)
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · exact (hpoly.add (CosPoly.const S _)).sub
      (CosPoly.sum _ f fun i _ => (CosPoly.wave (hw i)).scale _)
  · intro t
    have hle : (∑ i, f i t) ≤ ∑ i, 2 * |e i| := by
      refine Finset.sum_le_sum fun i _ => ?_
      calc
        f i t ≤ |f i t| := le_abs_self _
        _ = 2 * |e i| * |Real.cos (w i*t)| := by simp [f, abs_mul]
        _ ≤ 2 * |e i| := mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    change M + ∑ i, 2 * |e i| < T at hslack
    dsimp [W]
    linarith [hf t]
  · have hz : HasCT (fun t => ∑ i, f i t) 0 := by
      have h := HasCT.sum Finset.univ f (fun _ => 0) (fun i _ => by
        simpa [f] using (hc i).scale (2*e i))
      simpa using h
    have h := (hm.add (HasCT.const (T-M))).sub hz
    rw [show M + (T-M) - 0 = T by ring] at h
    exact h
  · intro j
    have hprod (i : ι) :
        HasCT (fun t => f i t * Real.cos (w j*t)) (if i = j then e j else 0) := by
      have h := (HasCT.pair (w i) (w j)).scale (2 * e i)
      by_cases hij : i = j
      · subst i
        simp only [hopp, ↓reduceIte, sub_self, zero_add] at h
        rw [show 2 * e j * (1/2) = e j by ring] at h
        simpa only [f, mul_assoc, ↓reduceIte] using h
      · simpa [f, mul_assoc, hopp, sub_eq_zero, hinj.eq_iff, hij] using h
    have hs : HasCT (fun t => (∑ i, f i t) * Real.cos (w j*t)) (e j) := by
      have h := HasCT.sum Finset.univ (fun i t => f i t * Real.cos (w j*t))
        (fun i => if i = j then e j else 0) (fun i _ => hprod i)
      simpa [Finset.sum_mul] using h
    have h := ((hh j).add ((hc j).scale (T-M))).sub hs
    rw [show H j + (T-M)*0 - e j = T * u j by dsimp [e]; ring] at h
    simpa only [W, sub_mul, add_mul] using h

end A60

end

/-! A sufficient certificate for a path. Only the finite frequency and
    coefficient data depend on the parity group and the modulus. -/
noncomputable section
namespace A60

open Real

/-- One representative of each opposite pair of requested frequencies.
    `total` is N times D and `goal` is the normalized target. -/
structure Block (ι : Type*) [Fintype ι] (S : AddSubgroup ℝ) where
  freq : ι → ℝ
  goal : ι → ℝ
  seed : ℝ → ℝ
  mass : ℝ
  total : ℝ
  raw : ι → ℝ
  mem : ∀ i, freq i ∈ S
  distinct : Function.Injective freq
  nonzero : ∀ i, freq i ≠ 0
  noOpp : ∀ i j, freq i + freq j ≠ 0
  pos : 0 < total
  nonneg : ∀ t, 0 ≤ seed t
  poly : CosPoly S seed
  constant : HasCT seed mass
  shifted : ∀ i, HasCT (fun t => seed t * cos (freq i*t)) (raw i)
  slack : mass + ∑ i, 2 * |raw i - total * goal i| < total

namespace Block
variable {ι : Type*} [Fintype ι] {S : AddSubgroup ℝ}

def Hit (b : Block ι S) (u a : ℝ) : Prop :=
  (u = 0 ∧ a = 1) ∨ ∃ i, (u = b.freq i ∨ u = -b.freq i) ∧ a = b.goal i

theorem Hit.mem {b : Block ι S} {u a : ℝ} (h : Hit b u a) : u ∈ S := by
  rcases h with ⟨rfl, _⟩ | ⟨i, e, _⟩
  · exact S.zero_mem
  rcases e with rfl | rfl
  · exact b.mem i
  · exact S.neg_mem (b.mem i)

theorem realize (b : Block ι S) :
    ∃ W : ℝ → ℝ, (∀ t, 0 < W t) ∧ CosPoly S W ∧ HasCT W b.total ∧
      ∀ u a, b.Hit u a → HasCT (fun t => W t * cos (u*t)) (b.total*a) := by
  obtain ⟨W, hp, hw, hm, hg⟩ := correction_in b.freq b.distinct b.nonzero b.noOpp
    b.seed b.mass b.total b.raw b.goal b.nonneg b.constant b.shifted b.poly b.mem b.slack
  refine ⟨W, hw, hp, hm, ?_⟩
  intro u a h
  rcases h with ⟨rfl, rfl⟩ | ⟨i, e, rfl⟩
  · simpa using hm
  rcases e with rfl | rfl
  · exact hg i
  · simpa only [neg_mul, Real.cos_neg] using hg i

end Block

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {S R : AddSubgroup ℝ} {N : ℕ}

/-- The one-block form used for odd q. -/
theorem uniform_of_one_block (b : Block ι S)
    (h : ∀ r s : Fin N, r ≠ s →
      b.Hit (eigenvalue r - eigenvalue s) (targetMoment r s)) :
    UniformLaw N := by
  obtain ⟨W,hw,_,hm,hg⟩ := b.realize
  exact uniform_of_ct W b.total hw b.pos hm fun r s hrs => hg _ _ (h r s hrs)

/-- The two-block form used for even q. The product gives the internal
    moments and both signs of every cross-group gap. -/
theorem uniform_of_two_blocks (b : Block ι S) (c : Block κ R) (hd : Disjoint S R)
    (h : ∀ r s : Fin N, r ≠ s → ∃ u v a d,
      b.Hit u a ∧ c.Hit v d ∧ eigenvalue r - eigenvalue s = u+v ∧ targetMoment r s = a*d) :
    UniformLaw N := by
  obtain ⟨W,hw,pw,_,hwg⟩ := b.realize
  obtain ⟨V,hv,pv,_,hvg⟩ := c.realize
  have he {u v a d} (hb : b.Hit u a) (hc : c.Hit v d) :
      HasCT (fun t => W t * V t * cos ((u+v)*t)) ((b.total*c.total)*(a*d)) := by
    rw [show b.total*c.total*(a*d) = b.total*a*(c.total*d) by ring]
    exact CosPoly.factor hd hb.mem hc.mem pw pv (hwg _ _ hb) (hvg _ _ hc)
  refine uniform_of_ct (fun t => W t * V t) (b.total*c.total)
    (fun t => mul_pos (hw t) (hv t)) (mul_pos b.pos c.pos) ?_ ?_
  · simpa using he (show b.Hit 0 1 from Or.inl ⟨rfl,rfl⟩)
      (show c.Hit 0 1 from Or.inl ⟨rfl,rfl⟩)
  · intro r s hrs
    obtain ⟨u,v,a,d,hb,hc,heq,ht⟩ := h r s hrs
    rw [heq,ht]
    exact he hb hc

end A60

end

noncomputable section
namespace A60

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {S R : AddSubgroup ℝ} {N : ℕ}

theorem Block.Hit.neg {b : Block ι S} {x a : ℝ} (h : b.Hit x a) : b.Hit (-x) a := by
  rcases h with ⟨rfl,rfl⟩ | ⟨i, e, rfl⟩
  · exact Or.inl ⟨neg_zero, rfl⟩
  · refine Or.inr ⟨i, ?_, rfl⟩
    rcases e with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg _)

theorem Block.Hit.zero (b : Block ι S) : b.Hit 0 1 := Or.inl ⟨rfl,rfl⟩

theorem eigenvalue_rev (i : Fin N) : eigenvalue i.rev = - eigenvalue i := by
  have he : (i.rev.val : ℝ) + ((i.val : ℝ)+1) = (N : ℝ) := by
    exact_mod_cast (show i.rev.val + (i.val+1) = N by rw [Fin.val_rev]; omega)
  unfold eigenvalue
  rw [show ((i.rev.val : ℝ) + 1) * Real.pi / (N+1) =
    Real.pi - ((i.val : ℝ)+1) * Real.pi / (N+1) by
      field_simp
      linear_combination he]
  rw [Real.cos_pi_sub, mul_neg]

/-- For odd q take only the even labels (odd zero-based indices). -/
theorem odd_q_of_representatives (hN : N % 2 = 0) (b : Block ι S)
    (diff : ∀ i j : Fin N, i.val % 2 = 1 → j.val % 2 = 1 → i ≠ j →
      b.Hit (eigenvalue i - eigenvalue j) (-(1/(N : ℝ))))
    (plus : ∀ i j : Fin N, i.val % 2 = 1 → j.val % 2 = 1 →
      b.Hit (eigenvalue i + eigenvalue j) 0) : UniformLaw N := by
  apply uniform_of_one_block b
  intro r s hrs
  rw [targetMoment, if_neg hrs]
  have er := Fin.val_rev r
  have es := Fin.val_rev s
  by_cases hr : r.val % 2 = 1 <;> by_cases hs : s.val % 2 = 1
  · rw [if_pos (by omega)]
    exact diff _ _ hr hs hrs
  · rw [if_neg (by omega)]
    simpa only [eigenvalue_rev, sub_eq_add_neg] using plus r s.rev hr (by omega)
  · rw [if_neg (by omega)]
    have h := (plus r.rev s (by omega) hs).neg
    rwa [eigenvalue_rev, neg_add, neg_neg, ← sub_eq_add_neg] at h
  · rw [if_pos (by omega)]
    have h := diff s.rev r.rev (by omega) (by omega) (Fin.rev_injective.ne hrs.symm)
    rwa [eigenvalue_rev, eigenvalue_rev, neg_sub_neg] at h

/-- Reduced moments within one parity group for even q. The flag is
    encoded by the required value for the single-frequency tests. -/
structure GroupTargets (b : Block ι S) (p : ℕ) (single : ℝ) (N : ℕ) : Prop where
  one : ∀ i : Fin N, i.val % 2 = p → 2*i.val+1 < N → b.Hit (eigenvalue i) single
  minus : ∀ i j : Fin N, i.val % 2 = p → j.val % 2 = p →
    2*i.val+1 < N → 2*j.val+1 < N → i ≠ j →
      b.Hit (eigenvalue i - eigenvalue j) (-(1/(N : ℝ)))
  plus : ∀ i j : Fin N, i.val % 2 = p → j.val % 2 = p →
    2*i.val+1 < N → 2*j.val+1 < N →
      b.Hit (eigenvalue i + eigenvalue j) (-(1/(N : ℝ)))

theorem eigenvalue_mid (r : Fin N) (h : 2*r.val+1 = N) : eigenvalue r = 0 := by
  have he := eigenvalue_rev r
  rw [show r.rev = r by ext; rw [Fin.val_rev]; omega] at he
  linarith

theorem GroupTargets.left {b : Block ι S} {p : ℕ} {a : ℝ}
    (g : GroupTargets b p a N) (hN : N % 2 = 1)
    (r : Fin N) (hr : r.val % 2 = p) (hne : 2*r.val+1 ≠ N) :
    b.Hit (eigenvalue r) a := by
  by_cases h : 2*r.val+1 < N
  · exact g.one r hr h
  have er := Fin.val_rev r
  simpa only [eigenvalue_rev, neg_neg] using (g.one r.rev (by omega) (by omega)).neg

theorem GroupTargets.internal {b : Block ι S} {p : ℕ} {a : ℝ}
    (g : GroupTargets b p a N) (hN : N % 2 = 1)
    (hc : N / 2 % 2 = p → a = -(1/(N : ℝ)))
    (r s : Fin N) (hr : r.val % 2 = p) (hs : s.val % 2 = p) (hrs : r ≠ s) :
    b.Hit (eigenvalue r - eigenvalue s) (-(1/(N : ℝ))) := by
  by_cases h₁ : 2*r.val+1 = N
  · rw [eigenvalue_mid _ h₁, zero_sub, ← hc (by omega)]
    exact (g.left hN s hs (by omega)).neg
  by_cases h₂ : 2*s.val+1 = N
  · rw [eigenvalue_mid _ h₂, sub_zero, ← hc (by omega)]
    exact g.left hN r hr h₁
  have er := Fin.val_rev r
  have es := Fin.val_rev s
  by_cases fr : 2*r.val+1 < N <;> by_cases fs : 2*s.val+1 < N
  · exact g.minus r s hr hs fr fs hrs
  · simpa only [eigenvalue_rev, sub_eq_add_neg] using g.plus r s.rev hr (by omega) fr (by omega)
  · have h := (g.plus r.rev s (by omega) hs (by omega) fs).neg
    rwa [eigenvalue_rev, neg_add, neg_neg, ← sub_eq_add_neg] at h
  · have h := g.minus s.rev r.rev (by omega) (by omega) (by omega) (by omega)
      (Fin.rev_injective.ne hrs.symm)
    rwa [eigenvalue_rev, eigenvalue_rev, neg_sub_neg] at h

/-- The parity opposite the central mode has single target zero. -/
theorem even_q_of_representatives (hN : N % 2 = 1)
    (b : Block ι S) (c : Block κ R) (hd : Disjoint S R)
    (hb : GroupTargets b (1 - N / 2 % 2) 0 N)
    (hc : GroupTargets c (N / 2 % 2) (-(1/(N : ℝ))) N) : UniformLaw N := by
  have hsingle (r : Fin N) (hr : r.val % 2 = N / 2 % 2) :
      ∃ a, c.Hit (eigenvalue r) a := by
    by_cases h : 2*r.val+1 = N
    · rw [eigenvalue_mid r h]
      exact ⟨_, Block.Hit.zero c⟩
    · exact ⟨_, hc.left hN r hr h⟩
  apply uniform_of_two_blocks b c hd
  intro r s hrs
  rw [targetMoment, if_neg hrs]
  by_cases hr : r.val % 2 = N / 2 % 2 <;> by_cases hs : s.val % 2 = N / 2 % 2
  · rw [if_pos (by omega)]
    exact ⟨_,_,_,_, Block.Hit.zero b, hc.internal hN (fun _ => rfl) r s hr hs hrs,
      (zero_add _).symm, (one_mul _).symm⟩
  · rw [if_neg (by omega)]
    obtain ⟨a, ha⟩ := hsingle r hr
    exact ⟨_,_,_,_, (hb.left hN s (by omega) (by omega)).neg, ha, by ring, (zero_mul _).symm⟩
  · rw [if_neg (by omega)]
    obtain ⟨a, ha⟩ := hsingle s hs
    exact ⟨_,_,_,_, hb.left hN r (by omega) (by omega), ha.neg, by ring, (zero_mul _).symm⟩
  · rw [if_pos (by omega)]
    exact ⟨_,_,_,_, hb.internal hN (by omega) r s (by omega) (by omega) hrs,
      Block.Hit.zero c, (add_zero _).symm, (mul_one _).symm⟩

end A60

end
