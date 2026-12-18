import A60.MomentTest
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac

open A60.PathWalk

/-! Probability measures on the real time axis, with its Borel sigma algebra. -/

noncomputable section
namespace A60
open MeasureTheory Finset

variable {N : ℕ}

/-- One and the same probability measure on time must work at all ordered vertex pairs. -/
def BorelLaw (N : ℕ) : Prop :=
  ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
    ∀ u v : Fin N, (∫ t, mixingMatrix N t u v ∂μ) = 1 / (N : ℝ)

theorem UniformLaw.borel (h : UniformLaw N) : BorelLaw N := by
  obtain ⟨k,_,t,w,_,hw,hs,hm⟩ := h
  let ν (i : Fin k) := ENNReal.ofReal (w i) • Measure.dirac (t i)
  refine ⟨∑ i, ν i,⟨?_⟩,?_⟩
  · rw [Measure.finsetSum_apply]
    simp only [ν,Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (hw i).le),hs,ENNReal.ofReal_one]
  · intro u v
    rw [integral_finsetSum_measure]
    · apply Eq.trans _ (hm u v)
      apply sum_congr rfl
      intro i _
      unfold ν
      rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal
        (hw i).le,smul_eq_mul]
    · intro i _
      exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem SmallLaw.borel (h : SmallLaw N) : BorelLaw N := by
  obtain ⟨k,hk,_,t,w,_,ht,hw,hs,hm⟩ := h
  exact UniformLaw.borel ⟨k,hk,t,w,ht,hw,hs,hm⟩

end A60
end

noncomputable section
namespace A60
open MeasureTheory Finset

variable {N : ℕ}

def cosineMean (μ : Measure ℝ) (x : ℝ) := ∫ t, Real.cos (x*t) ∂μ

theorem cosineMean_neg (μ : Measure ℝ) (x : ℝ) :
    cosineMean μ (-x) = cosineMean μ x := by
  simp [cosineMean,neg_mul,Real.cos_neg]

theorem integrable_phase (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    Integrable (fun t => Real.cos (x*t)) μ := by
  apply (integrable_const (μ:=μ) (1:ℝ)).mono'
  · exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t => by
      simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (x*t)

theorem integrated_expansion (μ : Measure ℝ) [IsProbabilityMeasure μ] (u v : Fin N) :
    (∫ t, mixingMatrix N t u v ∂μ) =
    ∑ r : Fin N, ∑ s : Fin N, cosineMean μ (eigenvalue r-eigenvalue s) *
      (projector r u v * projector s u v) := by
  let H (r s : Fin N) (t : ℝ) := Real.cos ((eigenvalue r-eigenvalue s)*t) *
    (projector r u v * projector s u v)
  have hi (r s : Fin N) : Integrable (H r s) μ := (integrable_phase _ _).mul_const _
  have hj (r : Fin N) : Integrable (fun t => ∑ s, H r s t) μ :=
    integrable_finsetSum _ (fun s _ => hi r s)
  simp_rw [mixing_expansion]
  rw [integral_finsetSum _ (fun r _ => hj r)]
  apply sum_congr rfl
  intro r _
  rw [integral_finsetSum _ (fun s _ => hi r s)]
  apply sum_congr rfl
  intro s _
  exact integral_mul_const _ _

end A60
end

noncomputable section
namespace A60
open MeasureTheory

variable {N : ℕ}

theorem BorelLaw.noCollision (h : BorelLaw N) : NoCollision N := by
  obtain ⟨μ,hμ,hm⟩ := h
  let _ := hμ
  apply MomentTest.necessary (cosineMean μ) (cosineMean_neg μ)
  intro u v
  exact (integrated_expansion μ u v).symm.trans (hm u v)

/-- Gap equality forces agreement of the parity of the two differences, including
    unordered pairs and zero gaps. The underlying labels start at 1. -/
def ParityConsistent (N : ℕ) : Prop :=
  ∀ r s a b : Fin N, eigenvalue r - eigenvalue s = eigenvalue a - eigenvalue b →
    (pathLabel s - pathLabel r) % 2 = (pathLabel b - pathLabel a) % 2

theorem ParityConsistent.noCollision (h : ParityConsistent N) : NoCollision N := by
  intro r s a b hrs hab he
  have hp := h r s a b he
  unfold pathLabel at hp
  omega

theorem BorelLaw.forced (h : BorelLaw N) :
    ∃ F : ℝ → ℝ, ∀ r s : Fin N, F (eigenvalue r - eigenvalue s) = targetMoment r s := by
  obtain ⟨μ,hμ,hm⟩ := h
  let _ := hμ
  have ht : MomentTest.Compatible N (cosineMean μ) :=
    fun u v => (integrated_expansion μ u v).symm.trans (hm u v)
  refine ⟨cosineMean μ,fun r s => ?_⟩
  rcases lt_trichotomy r s with h|h|h
  · exact MomentTest.forced _ (cosineMean_neg μ) ht h
  · subst s
    simp [targetMoment,cosineMean]
  · have he : targetMoment s r = targetMoment r s := by
      simp only [targetMoment,if_neg h.ne,if_neg h.ne',eq_comm (a:=s.val%2)]
    rw [← neg_sub,cosineMean_neg,MomentTest.forced _ (cosineMean_neg μ) ht h,he]

theorem BorelLaw.parity (h : BorelLaw N) : ParityConsistent N := by
  obtain ⟨F,hF⟩ := h.forced
  intro r s a b he
  have hh := (hF r s).symm.trans ((congrArg F he).trans (hF a b))
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by have := r.isLt;omega)
  unfold pathLabel
  unfold targetMoment at hh
  split_ifs at hh <;> first | omega | norm_num [hn] at hh

end A60
end
