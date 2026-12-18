import A60.Sampling

open A60.PathWalk A60.CosineQuadrature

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
