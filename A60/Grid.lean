import A60.CyclotomicGrid

/-!
# Small-weight relations for large primes

The two bounds here use the cutoffs for the parity classification.
-/
noncomputable section
namespace A60.Grid
open Polynomial Finset
export A60.CyclotomicGrid (mod_power conjugate_zero encode encode_value all_modes delta
  constant_of_modes slice_iff shift_coprime residue_iff weight row
  weight_zero singleton sparse_row)

variable {p m : ℕ} {z : ℂ}

theorem ordinary_large (hp : p.Prime) (hl : 11 ≤ p) (hm : 0 < m)
    (hcop : p.Coprime m) (hz : IsPrimitiveRoot z (p*m)) (a : ℕ → ℕ → ℤ)
    (hw : (∑ i ∈ range p, weight m (a i)) ≤ 10)
    (he : (∑ i ∈ range p, aeval (z^p) (row m (a i)) * (z^m)^i) = 0) :
    ∀ i, i < p → aeval (z^p) (row m (a i)) = 0 := by
  obtain ⟨j,hj,hwj⟩ := sparse_row (p := p) (fun i => weight m (a i)) 1 (by omega)
  have hf := (slice_iff hp hm hcop hz (fun i => row m (a i))).mp he
  intro i hi
  rw [hf i hi, ← hf j hj, weight_zero (a j) (by omega), map_zero]

/-- The common value of a non-splitting folded block of weight at most
    ten must be +1 or -1. Its symmetry is forced by odd order. -/
theorem folded_large (hp : p.Prime) (hl : 11 ≤ p) (hm : 0 < m) (ho : Odd m)
    (hcop : p.Coprime m) (hz : IsPrimitiveRoot z (p*m)) (a : ℕ → ℕ → ℤ)
    (hw : (∑ i ∈ range p, weight m (a i)) ≤ 20)
    (he : (∑ i ∈ range p, aeval (z^p) (row m (a i)) * (z^m)^i) = 0)
    (y : ℂ) (hy : y = aeval (z^p) (row m (a 0))) (hn : y ≠ 0)
    (hs : star y = y ∨ star y = -y) :
    (y = 1 ∨ y = -1) ∧ star y = y := by
  obtain ⟨j,hj,hwj⟩ := sparse_row (p := p) (fun i => weight m (a i)) 2 (by omega)
  have hf := (slice_iff hp hm hcop hz (fun i => row m (a i))).mp he
  have heq : y = aeval (z^p) (row m (a j)) := hy.trans (hf j hj).symm
  have hw₁ : weight m (a j) = 1 := by
    by_contra hg
    rw [weight_zero (a j) (by omega), map_zero] at heq
    exact hn heq
  obtain ⟨i,_,hi⟩ := singleton (a j) hw₁
  have hz₁ : IsPrimitiveRoot (z^p) m := hz.pow (Nat.mul_pos hp.pos hm) rfl
  have hym : y^m = 1 ∨ y^m = -1 := by
    have hpow : ((z^p)^i)^m = 1 := by
      rw [← pow_mul, mul_comm i m, pow_mul, hz₁.pow_eq_one, one_pow]
    rcases hi with hi|hi
    · left
      rw [heq,hi,map_pow,aeval_X,hpow]
    · right
      rw [heq,hi,map_neg,map_pow,aeval_X,ho.neg_pow,hpow]
  have hs' : star y = y := by
    rcases hs with hs|hs
    · exact hs
    · have hm' : star (y^m) = -(y^m) := by rw [star_pow,hs,ho.neg_pow]
      rcases hym with h|h <;> norm_num [h] at hm'
  have hnorm : ‖y‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg y) zero_le_one hm.ne').mp
    rw [← norm_pow]
    rcases hym with h|h <;> simp [h]
  have he' : y^2 = 1 := by
    rw [sq, show y * y = y * star y by rw [hs']]
    have hyy := Complex.mul_conj y
    rw [Complex.normSq_eq_norm_sq, hnorm] at hyy
    simpa only [one_pow, Complex.ofReal_one, Complex.star_def] using hyy
  exact ⟨sq_eq_one_iff.mp he', hs'⟩

end A60.Grid
end
