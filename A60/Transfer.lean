import A60.Moments
import A60.PhaseOrbits

open A60.PhaseOrbits

/-
The orbit-group and Haar arguments below adapt PositiveOrbitTransfer from
The Omega Institute's trureturing project (Apache-2.0). Modified for the
4p spectrum, including the mode of eigenvalue zero. See NOTICE.
-/
noncomputable section
namespace A60.FourPrime
open Set MeasureTheory
open WeightedPhaseRelationLattice PositiveTimeConvexity
variable {p : ℕ}

private def flow (p : ℕ) : Multiplicative ℝ →* (Mode p → Circle) where
  toFun t := orbit p t.toAdd
  map_one' := by ext i; simp [orbit]
  map_mul' t s := by
    funext i
    change Circle.exp (freq p i * (t.toAdd + s.toAdd)) = _
    simp [orbit,mul_add,Circle.exp_add]

def groupOf (p : ℕ) : Subgroup (Mode p → Circle) := (flow p).range.topologicalClosure

theorem group_closure (p : ℕ) :
    (groupOf p : Set (Mode p → Circle)) = closure (range (orbit p)) := by
  rw [groupOf,Subgroup.topologicalClosure_coe,MonoidHom.coe_range]
  rfl

lemma orbit_mem (p : ℕ) (t : ℝ) : orbit p t ∈ groupOf p := by
  change orbit p t ∈ (groupOf p : Set (Mode p → Circle))
  rw [group_closure]
  exact subset_closure (mem_range_self _)

lemma haar_zero [MeasurableSpace (groupOf p)] [BorelSpace (groupOf p)]
    {μ : Measure (groupOf p)} [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] :
    (∫ z : groupOf p, moment (z : Mode p → Circle) ∂μ) = 0 := by
  have hc : Continuous (fun z : groupOf p => moment (z : Mode p → Circle)) :=
    (moment_continuous p).comp continuous_subtype_val
  have hfi : Integrable (fun z : groupOf p => moment (z : Mode p → Circle)) μ := by
    have : CompactSpace (groupOf p) :=
      isCompact_iff_compactSpace.mp (flow p).range.isClosed_topologicalClosure.isCompact
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  funext j
  rw [eval_integral (fun i => hfi.eval i)]
  change (∫ z : groupOf p, moment (z : Mode p → Circle) j ∂μ) = 0
  let t := Real.pi / gap j
  let g : groupOf p := ⟨orbit p t, orbit_mem p t⟩
  have ht : gap j * t = Real.pi := mul_div_cancel₀ _ (gap_ne j)
  apply integral_eq_zero_of_mul_left_eq_neg (g := g)
  intro z
  change moment (orbit p t * (z : Mode p → Circle)) j = _
  simp only [moment,char_mul,char_time,ht,Circle.coe_mul,Circle.coe_exp,
    Complex.exp_pi_mul_I,neg_one_mul,Complex.neg_re]

theorem zero_interior (p : ℕ) :
    (0 : Coord p → ℝ) ∈ intrinsicInterior ℝ
      (closure (convexHull ℝ ((moment ∘ orbit p) '' Ioi 0))) := by
  let G := groupOf p
  let : CompactSpace G :=
    isCompact_iff_compactSpace.mp (flow p).range.isClosed_topologicalClosure.isCompact
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haarMeasure ⊤
  let : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let f : G → Coord p → ℝ := moment ∘ Subtype.val
  have hf : Continuous f := (moment_continuous p).comp continuous_subtype_val
  have hfi : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hzero : (∫ z, f z ∂μ) = 0 := haar_zero
  have hinner := zero_mem_intrinsicInterior_of_integral_eq_zero hf hfi hzero
  have horbit : (G : Set (Mode p → Circle)) = closure (orbit p '' Ioi 0) := by
    rw [group_closure]
    exact ((closure_real_phase_orbit (freq p)).2 0).2.symm
  have hrange : range f = moment '' (G : Set (Mode p → Circle)) := by
    rw [show f = moment ∘ Subtype.val from rfl, range_comp]
    congr 1
    exact Subtype.range_coe_subtype
  have hclosure : closure (range f) = closure ((moment ∘ orbit p) '' Ioi 0) := by
    rw [hrange,horbit,closure_image_closure (moment_continuous p),image_image]
    rfl
  rw [← closedConvexHull_closure_eq_closedConvexHull (s := range f), hclosure,
    closedConvexHull_closure_eq_closedConvexHull, closedConvexHull_eq_closure_convexHull] at hinner
  exact hinner

/-- Transfer of the explicit phase mixture to an exact finite law on positive times. -/
theorem obtain_times (hp : p.Prime) (h : 7 ≤ p) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ (2*p-1)^2 + (2*p-1) + 1 ∧
      ∃ (t v : Fin k → ℝ), Function.Injective t ∧ (∀ j, 0 < t j) ∧
        (∀ j, 0 < v j) ∧ (∑ j, v j) = 1 ∧
        ∀ r : Coord p, (∑ j, v j * Real.cos (gap r * t j)) = desired r := by
  have ho := hp.odd_of_ne_two (by omega)
  obtain ⟨m,x,w,hw,hm,hex⟩ := (law ho h).finite
  have hz (i : Fin m) : phase (x i) ∈ closure (orbit p '' Ioi 0) := by
    have hc := closure_real_phase_orbit (freq p)
    change phase (x i) ∈ closure ((fun t i => Circle.exp (freq p i * t)) '' Ioi 0)
    rw [(hc.2 0).2,hc.1]
    exact compatible hp h (x i)
  have he : (∑ i, w i • moment (phase (x i))) =
      (delta p * (4*(p:ℝ)-1)) • (desired (p := p)) := by
    funext j
    have hc := stretched ho h j
    rw [hex] at hc
    have hr := congrArg Complex.re hc
    simp only [Complex.re_sum, Complex.re_ofReal_mul, Complex.ofReal_re] at hr
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,moment]
    exact hr
  obtain ⟨k,hk,hb,t,v,ht,htp,hv,hs,hv'⟩ :=
    exists_positive_time_law_of_stretch (moment_continuous p) (zero_interior p)
      (phase ∘ x) w desired _ hz hw hm (stretch h) he
  refine ⟨k,hk,?_,t,v,ht,htp,hv,hs,?_⟩
  · simpa [Coord,Mode,pow_two] using hb
  intro r
  have hr := congrFun hv' r
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,moment_time] using hr

end A60.FourPrime
