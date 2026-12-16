import A60.Quadrature

noncomputable section
namespace A60

/-- All quadratures annihilating a fixed finite set of nonconstant cosine
    modes give the indicated mean. This treats frequency collisions exactly. -/
def HasCT (f : ℝ → ℝ) (m : ℝ) : Prop :=
  ∃ S : Finset ℝ, ∀ (n : ℕ) (t : Fin n → ℝ),
    (∀ w ∈ S, w ≠ 0 → (∑ i, Real.cos (w * t i)) = 0) →
      (∑ i, f (t i)) = (n : ℝ)*m

namespace HasCT
variable {f g : ℝ → ℝ} {m k : ℝ}

theorem const (x : ℝ) : HasCT (fun _ => x) x :=
  ⟨∅, fun n t _ => by simp⟩

theorem cosine (w : ℝ) :
    HasCT (fun t => Real.cos (w*t)) (if w = 0 then 1 else 0) := by
  classical
  by_cases hw : w = 0
  · simpa [hw] using const 1
  refine ⟨{w}, fun n t h => ?_⟩
  simpa [hw] using h w (by simp) hw

theorem add (hf : HasCT f m) (hg : HasCT g k) :
    HasCT (fun t => f t + g t) (m+k) := by
  classical
  obtain ⟨s, hs⟩ := hf
  obtain ⟨r, hr⟩ := hg
  refine ⟨s ∪ r, fun n t h => ?_⟩
  rw [Finset.sum_add_distrib, hs n t (fun w hw => h w (Finset.mem_union_left _ hw)),
      hr n t (fun w hw => h w (Finset.mem_union_right _ hw)), mul_add]

theorem scale (hf : HasCT f m) (a : ℝ) :
    HasCT (fun t => a * f t) (a*m) := by
  obtain ⟨s, hs⟩ := hf
  refine ⟨s, fun n t h => ?_⟩
  rw [← Finset.mul_sum, hs n t h]
  ring

theorem sub (hf : HasCT f m) (hg : HasCT g k) :
    HasCT (fun t => f t - g t) (m-k) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ) (M : ι → ℝ)
    (h : ∀ i ∈ s, HasCT (F i) (M i)) :
    HasCT (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem pair (u v : ℝ) :
    HasCT (fun t => Real.cos (u*t) * Real.cos (v*t))
      (((if u + v = 0 then 1 else 0) + (if u - v = 0 then 1 else 0)) / 2) := by
  have h := ((cosine (u+v)).add (cosine (u-v))).scale (1/2)
  convert h using 1
  · funext t
    rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]
    ring
  · ring

/-- A single strictly positive time list can realize any finite set of
    constant coefficients simultaneously, including the normalization. -/
theorem simultaneous {ι : Type*} [Fintype ι]
    (F : ι → ℝ → ℝ) (M : ι → ℝ) (h : ∀ i, HasCT (F i) (M i)) :
    ∃ n : ℕ, 0 < n ∧ ∃ t : Fin n → ℝ, (∀ j, 0 < t j) ∧
      ∀ i, (∑ j, F i (t j)) = (n : ℝ) * M i := by
  classical
  unfold HasCT at h
  choose S hS using h
  obtain ⟨n, hn, t, ht, hzero⟩ :=
    half_period_rule (Finset.univ.biUnion S)
  refine ⟨n, hn, t, ht, fun i => hS i n t ?_⟩
  intro w hw hne
  simpa only [add_zero] using
    hzero w (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hw⟩) hne 0

end HasCT
end A60
