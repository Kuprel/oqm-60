import A60.Classification

open MeasureTheory
open scoped Classical

/-- Direct reading of Conjecture 1.5 using only Mathlib in the statement. -/
theorem checked_path_statement (q : ℕ) (hq : 3 ≤ q) :
    (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∀ u v : Fin (q-1),
      (∫ t : ℝ, Complex.normSq
        (NormedSpace.exp (((t : ℂ) * Complex.I) •
          (SimpleGraph.pathGraph (q-1)).adjMatrix ℂ) u v) ∂μ) = 1 / ((q : ℝ) - 1)) ↔
    (let θ := fun r : Fin (q-1) => 2 * Real.cos (((r.val : ℝ) + 1) * Real.pi / (q : ℝ))
     ∀ r s a b : Fin (q-1), θ r - θ s = θ a - θ b →
        ((s.val : ℤ) - r.val) % 2 = ((b.val : ℤ) - a.val) % 2) := by
  have h1 : 1 ≤ q := by omega
  have h := A60.uniform_average_mixing_iff_parity q hq
  simpa only [A60.PathWalk.mixingMatrix,A60.PathWalk.walk,A60.PathWalk.eigenvalue,A60.PathWalk.pathLabel,
    Nat.cast_sub h1,Nat.cast_one,sub_add_cancel,add_sub_add_right_eq_sub] using h

#print axioms checked_path_statement
