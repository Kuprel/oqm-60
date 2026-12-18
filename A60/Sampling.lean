import A60.PathWalk
import A60.CosineQuadrature

open A60.PathWalk A60.CosineQuadrature

noncomputable section
namespace A60

/-- The same finite law on positive times works for every ordered vertex pair.
    Repeated times are allowed. -/
def UniformLaw (N : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ t w : Fin k → ℝ,
    (∀ i, 0 < t i) ∧ (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
    ∀ u v : Fin N, (∑ i, w i * mixingMatrix N (t i) u v) = 1 / (N : ℝ)

/-- Weight the simultaneous quadrature by the given positive function.
    The mass may be unnormalized. -/
theorem uniform_of_ct {N : ℕ} (F : ℝ → ℝ) (M : ℝ)
    (hpos : ∀ t, 0 < F t) (hM : 0 < M) (hF : HasCT F M)
    (hg : ∀ r s : Fin N, r ≠ s →
      HasCT (fun t => F t * Real.cos ((eigenvalue r - eigenvalue s)*t))
        (M * targetMoment r s)) :
    UniformLaw N := by
  classical
  let P : Option (Fin N × Fin N) → ℝ → ℝ
    | none => F
    | some (r, s) => fun t => F t * Real.cos ((eigenvalue r - eigenvalue s)*t)
  let a : Option (Fin N × Fin N) → ℝ
    | none => M
    | some (r, s) => M * targetMoment r s
  have h (i) : HasCT (P i) (a i) := by
    rcases i with _ | ⟨r, s⟩
    · exact hF
    · by_cases hrs : r = s
      · subst s
        simpa [P, a, targetMoment] using hF
      · exact hg r s hrs
  obtain ⟨k,hk,t,ht,havg⟩ := HasCT.simultaneous P a h
  let w := fun i => F (t i) / (k*M)
  have hp : 0 < (k : ℝ) * M := mul_pos (by exact_mod_cast hk) hM
  refine ⟨k, hk, t, w, ht, fun i => div_pos (hpos _) hp, ?_, ?_⟩
  · change (∑ i, F (t i) / (k*M)) = 1
    rw [← Finset.sum_div]
    have htotal : (∑ i, F (t i)) = (k : ℝ) * M := havg none
    rw [htotal, div_self hp.ne']
  · apply uniform_average_mixing_of_moments t w
    intro r s
    have hsum : (∑ i, F (t i) * Real.cos ((eigenvalue r - eigenvalue s) * t i)) =
        (k : ℝ) * (M * targetMoment r s) := havg (some (r, s))
    simp only [w, div_mul_eq_mul_div, ← Finset.sum_div, hsum]
    rw [← mul_assoc, mul_div_cancel_left₀ _ hp.ne']

end A60
