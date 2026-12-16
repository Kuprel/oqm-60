import A60.Path

/-!
Exact quadrature for finite cosine sums. No regularity or asymptotic
equidistribution hypotheses enter the construction.
-/
noncomputable section
namespace A60

open Real

/-- One common list of positive times kills every listed nonzero frequency
    at every initial time. The induction appends a half-period translate. -/
theorem half_period_rule (S : Finset ℝ) :
    ∃ n : ℕ, 0 < n ∧ ∃ t : Fin n → ℝ, (∀ i, 0 < t i) ∧
      ∀ w ∈ S, w ≠ 0 → ∀ a : ℝ, (∑ i, cos (w * (t i + a))) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by decide, fun _ => 1, fun _ => one_pos, by simp⟩
  | @insert w S _ ih =>
    obtain ⟨n, hn, t, ht, h⟩ := ih
    by_cases hw : w = 0
    · refine ⟨n, hn, t, ht, ?_⟩
      intro v hv hne
      exact h v ((Finset.mem_insert.mp hv).resolve_left (fun he => hne (he.trans hw))) hne
    let d := Real.pi / w
    have hd : w * d = Real.pi := mul_div_cancel₀ _ hw
    let t₁ := fun i => t i + |d|
    let t₂ := fun i => t i + |d| + d
    refine ⟨n+n, by omega, Fin.append t₁ t₂, ?_, ?_⟩
    · intro i
      refine Fin.addCases (motive := fun j => 0 < Fin.append t₁ t₂ j) ?_ ?_ i
      · intro j
        simp only [Fin.append_left, t₁]
        exact add_pos_of_pos_of_nonneg (ht j) (abs_nonneg _)
      · intro j
        simp only [Fin.append_right, t₂]
        linarith [ht j, neg_le_abs d]
    · intro v hv hne a
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, t₁, t₂]
      rcases Finset.mem_insert.mp hv with rfl | hv
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [show v * (t i + |d| + d + a) = v * (t i + |d| + a) + Real.pi by
              linear_combination hd, Real.cos_add_pi, add_neg_cancel]
      · simp only [add_assoc]
        rw [h v hv hne, h v hv hne, add_zero]

end A60
