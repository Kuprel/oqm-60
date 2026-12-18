import A60.Lift
import A60.Transfer

open A60.PathWalk A60.FourPrime

/-! Uniform average mixing on the path with 4p − 1 vertices. -/
namespace A60

/-- Exact uniformity for every pair of vertices of a single path, all using
the same finite positive-time law. The walk is the matrix exponential of
the adjacency matrix of Mathlib's path graph. -/
theorem four_prime (p : ℕ) (hp : p.Prime) (h : 7 ≤ p) :
    ∃ (k : ℕ) (t w : Fin k → ℝ),
      1 ≤ k ∧ k ≤ (2*p-1)^2 + (2*p-1) + 1 ∧
      Function.Injective t ∧ (∀ j, 0 < t j) ∧ (∀ j, 0 < w j) ∧ (∑ j, w j) = 1 ∧
      ∀ u v : Fin (4*p-1),
        (∑ j, w j * mixingMatrix (4*p-1) (t j) u v) = 1 / ((4*p-1:ℕ):ℝ) := by
  obtain ⟨k,hk,hb,t,w,ht,htp,hw,hs,hm⟩ := obtain_times hp h
  exact ⟨k,t,w,hk,hb,ht,htp,hw,hs,
    uniform_average_mixing_of_moments t w (expand_moments h t w hs hm)⟩

/-- The smallest open modulus listed for A60 at the time of writing. -/
theorem FourPrime.path67 :
    ∃ (k : ℕ) (t w : Fin k → ℝ),
      1 ≤ k ∧ k ≤ 1123 ∧ Function.Injective t ∧
      (∀ j, 0 < t j) ∧ (∀ j, 0 < w j) ∧ (∑ j, w j) = 1 ∧
      ∀ u v : Fin 67, (∑ j, w j * mixingMatrix 67 (t j) u v) = 1 / (67:ℝ) := by
  simpa using four_prime 17 (by decide) (by decide)

end A60
