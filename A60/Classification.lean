import A60.Existence
import A60.BorelLaw

open A60.PathWalk

/-!
# Uniform average mixing on paths

The catalogue problem A60, Viren's Conjecture 1.5. The index `r : Fin N`
has one-based label `r.val + 1`. The law is a Borel probability measure on
the real line. A single law must give the required average at every ordered
pair of vertices of the path.
-/

noncomputable section
namespace A60
open MeasureTheory

variable {N : ℕ}

/-- Every admissible modulus has an exact Borel law, and the converse holds. -/
theorem borel_iff_admissible (hn : 2 ≤ N) : BorelLaw N ↔ Admissible (N+1) :=
  ⟨fun h => h.noCollision.admissible hn,fun h => (admissible_mixing h).borel⟩

/-- The finite law can have at most floor(N²/4) + 1 distinct, positive times. -/
theorem smallLaw_iff (hn : 2 ≤ N) : SmallLaw N ↔ NoCollision N :=
  ⟨fun h => h.borel.noCollision,mixing_of_noCollision hn⟩

theorem borel_iff_noCollision (hn : 2 ≤ N) : BorelLaw N ↔ NoCollision N :=
  ⟨BorelLaw.noCollision,fun h => (mixing_of_noCollision hn h).borel⟩

theorem noCollision_iff_admissible (hn : 2 ≤ N) : NoCollision N ↔ Admissible (N+1) :=
  (borel_iff_noCollision hn).symm.trans (borel_iff_admissible hn)

theorem finite_realization (hn : 2 ≤ N) (h : BorelLaw N) : SmallLaw N :=
  mixing_of_noCollision hn h.noCollision

/-- The parity formulation allows all ordered pairs, including zero gaps. -/
theorem viren (q : ℕ) (hq : 3 ≤ q) : BorelLaw (q-1) ↔ ParityConsistent (q-1) :=
  ⟨BorelLaw.parity,fun h => (borel_iff_noCollision (by omega : 2 ≤ q-1)).mpr h.noCollision⟩

/-- The complete divisibility criterion in the modulus used by the catalogue. -/
theorem classification (q : ℕ) (hq : 3 ≤ q) :
    BorelLaw (q-1) ↔ ¬(6 ∣ q ∧ 12 ≤ q) ∧ ¬15 ∣ q ∧ ¬21 ∣ q := by
  rw [borel_iff_admissible (by omega),show q-1+1=q by omega,Admissible,and_iff_right hq]

/-- A60 with the measure, averages and index parities written out. -/
theorem uniform_average_mixing_iff_parity (q : ℕ) (hq : 3 ≤ q) :
    (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ u v : Fin (q-1), (∫ t, mixingMatrix (q-1) t u v ∂μ) = 1 / ((q-1:ℕ):ℝ)) ↔
    (∀ r s a b : Fin (q-1),
      eigenvalue r - eigenvalue s = eigenvalue a - eigenvalue b →
      (pathLabel s - pathLabel r) % 2 = (pathLabel b - pathLabel a) % 2) :=
  viren q hq

end A60
end
