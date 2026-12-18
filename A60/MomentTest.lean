import A60.Support

open A60.PathWalk

/-! Testing the full path mixing matrix against cosine vectors to isolate each unordered spectral gap. -/

noncomputable section
namespace A60.MomentTest
open Finset Real

variable {N : ℕ} {r s a b : Fin N} {j k : ℤ}

def angle (k : ℤ) (u : Fin N) := (k:ℝ)*(pathLabel u : ℝ)*π / ((N:ℝ)+1)
def basis (k : ℤ) (u : Fin N) := sin (angle k u)
def test (k : ℤ) (u : Fin N) := cos (angle k u)

theorem bounds (r : Fin N) : 1 ≤ pathLabel r ∧ pathLabel r ≤ N := by
  unfold pathLabel;omega

theorem zero_basis (u : Fin N) : basis 0 u = 0 := by simp [basis,angle]

theorem top_basis (u : Fin N) : basis ((N:ℤ)+1) u = 0 := by
  have h : angle ((N:ℤ)+1) u = (pathLabel u:ℝ)*π := by
    unfold angle;push_cast;field_simp
  rw [basis,h,sin_int_mul_pi]

theorem neg_basis (k : ℤ) (u : Fin N) : basis (-k) u = -basis k u := by
  simp [basis,angle,neg_div]

theorem wrap_basis (k : ℤ) (u : Fin N) :
    basis (2*((N:ℤ)+1)-k) u = -basis k u := by
  have h : angle (2*((N:ℤ)+1)-k) u = -(angle k u) + (pathLabel u:ℝ)*(2*π) := by
    unfold angle;push_cast;field_simp;ring
  rw [basis,h,sin_add_int_mul_two_pi,sin_neg]
  rfl

def inner (k : ℤ) (s : Fin N) := (2 / ((N:ℝ)+1)) * ∑ u, basis k u * sine s u

theorem paired (k : ℤ) (s : Fin N) (hk : 1 ≤ k) (hk' : k ≤ N) :
    inner k s = if k = pathLabel s then 1 else 0 := by
  let r : Fin N := ⟨(k-1).toNat,by omega⟩
  have hr : pathLabel r = k := by unfold pathLabel r;simp;omega
  have eq : (r = s) ↔ k = pathLabel s := by rw [← hr];simp [pathLabel,Fin.ext_iff]
  have h := congrArg (fun A : Matrix (Fin N) (Fin N) ℝ => A r s) (sum_projectors N)
  simp only [Matrix.sum_apply,Matrix.one_apply,eq] at h
  rw [inner,mul_sum,← h]
  apply sum_congr rfl
  intro u _
  change _ = 2 / ((N:ℝ)+1) * (sine u r * sine u s)
  have hs (v : Fin N) : sine u v = sine v u := by unfold sine;rw [mul_comm (pathLabel u:ℝ)]
  rw [hs r,hs s,← hr]
  rfl

theorem inner_neg (k : ℤ) (s : Fin N) : inner (-k) s = -inner k s := by
  simp [inner,neg_basis,neg_mul,sum_neg_distrib]

theorem inner_wrap (k : ℤ) (s : Fin N) : inner (2*((N:ℤ)+1)-k) s = -inner k s := by
  simp [inner,wrap_basis,neg_mul,sum_neg_distrib]

theorem inner_val (s : Fin N) (hl : -(N:ℤ) ≤ k) (hr : k < 2*(N+1:ℤ)) :
    inner k s = (if k = pathLabel s then 1 else 0) -
      (if k = -pathLabel s ∨ k = 2*(N+1:ℤ)-pathLabel s then 1 else 0) := by
  have := bounds s
  by_cases h : k = 0
  · subst k
    simp only [inner,zero_basis,zero_mul,sum_const_zero,mul_zero]
    split_ifs <;> first | omega | norm_num
  by_cases ht : k = N+1
  · subst k
    simp only [inner,top_basis,zero_mul,sum_const_zero,mul_zero]
    split_ifs <;> first | omega | norm_num
  by_cases hn : k < 0
  · rw [show inner k s = -inner (-k) s by rw [inner_neg,neg_neg],paired _ _ (by omega) (by omega)]
    split_ifs <;> first | omega | norm_num
  by_cases hb : k ≤ N
  · rw [paired _ _ (by omega) hb]
    split_ifs <;> first | omega | norm_num
  have he : inner k s = -inner (2*(N+1:ℤ)-k) s := by rw [inner_wrap,neg_neg]
  rw [he,paired _ _ (by omega) (by omega)]
  split_ifs <;> first | omega | norm_num

end A60.MomentTest
end

noncomputable section
namespace A60.MomentTest
open Finset Real

variable {N : ℕ} {r s a b : Fin N} {j k : ℤ}

def probe (j : ℤ) (r s : Fin N) :=
  2 / ((N:ℝ)+1) * ∑ u, test j u * (sine r u * sine s u)

theorem probe_sum (j : ℤ) (r s : Fin N) :
    probe j r s = (inner (pathLabel r+j) s + inner (pathLabel r-j) s) / 2 := by
  rw [probe,inner,inner,← mul_add,← sum_add_distrib,mul_div_assoc,Finset.sum_div]
  congr 1
  apply sum_congr rfl
  intro u _
  have hp : angle (pathLabel r+j) u = angle (pathLabel r) u + angle j u := by
    unfold angle;push_cast;ring
  have hm : angle (pathLabel r-j) u = angle (pathLabel r) u - angle j u := by
    unfold angle;push_cast;ring
  rw [basis,basis,hp,hm,sin_add,sin_sub,test,show sine r u = sin (angle (pathLabel r) u) from rfl]
  ring

def Low (j : ℤ) (r s : Fin N) : Prop :=
  j = pathLabel s - pathLabel r ∨ j = pathLabel r - pathLabel s

def High (j : ℤ) (r s : Fin N) : Prop :=
  j = pathLabel s + pathLabel r ∨ j = 2*(N+1:ℤ) - (pathLabel s + pathLabel r)

theorem separates (hj : 0 < j) (hj' : j ≤ N+1) (r s : Fin N) :
    (0 < probe j r s ↔ Low j r s) ∧
    (probe j r s < 0 ↔ High j r s) ∧
    (probe j r s = 0 ↔ ¬Low j r s ∧ ¬High j r s) := by
  have hr := bounds r
  have hs := bounds s
  rw [probe_sum,inner_val _ (by omega) (by omega),inner_val _ (by omega) (by omega)]
  unfold Low High
  split_ifs <;> norm_num <;> omega

theorem low_high (hl : Low j r s) (hh : High k r s) : j < k := by
  have := bounds r
  have := bounds s
  unfold Low at hl
  unfold High at hh
  omega

theorem two_probes (hj : 0 < j) (hjk : j < k) (hk : k ≤ N+1) (r s : Fin N) :
    probe j r s * probe k r s ≤ 0 ∧
    (probe j r s * probe k r s ≠ 0 → Low j r s ∧ High k r s) := by
  have ht := separates hj (by omega) r s
  have ht' := separates (by omega) hk r s
  by_cases he : probe j r s * probe k r s = 0
  · exact ⟨he.le,fun h => (h he).elim⟩
  have h₁ : Low j r s ∨ High j r s := by
    by_contra! h
    exact he (mul_eq_zero_of_left (ht.2.2.mpr h) _)
  have h₂ : Low k r s ∨ High k r s := by
    by_contra! h
    exact he (mul_eq_zero_of_right _ (ht'.2.2.mpr h))
  have hh : Low j r s ∧ High k r s := by
    have := bounds r
    have := bounds s
    unfold Low High at *
    omega
  exact ⟨mul_nonpos_of_nonneg_of_nonpos (ht.1.mpr hh.1).le (ht'.2.1.mpr hh.2).le,fun _ => hh⟩

end A60.MomentTest
end

noncomputable section
namespace A60.MomentTest
open Finset Real

variable {N : ℕ} {r s a b : Fin N} {j k : ℤ}

theorem labels (h : r < s) : ∃ j k : ℤ, 0 < j ∧ j < k ∧ k ≤ N+1 ∧
    Low j r s ∧ High k r s := by
  let j := pathLabel s - pathLabel r
  let k := min (pathLabel s + pathLabel r) (2*(N+1:ℤ)-(pathLabel s + pathLabel r))
  have h₁ : Low j r s := Or.inl rfl
  have h₂ : High k r s := by unfold High k;omega
  refine ⟨j,k,?_,low_high h₁ h₂,?_,h₁,h₂⟩
  · unfold j pathLabel;omega
  · unfold k;omega

theorem same_labels (hl : Low j r s) (hh : High k r s)
    (hl' : Low j a b) (hh' : High k a b) :
    (a = r ∧ b = s) ∨ (a = s ∧ b = r) ∨
    (a = r.rev ∧ b = s.rev) ∨ (a = s.rev ∧ b = r.rev) := by
  have h₁ : pathLabel b - pathLabel a = pathLabel s - pathLabel r ∨
      pathLabel b - pathLabel a = pathLabel r - pathLabel s := by
    unfold Low at hl hl';omega
  have h₂ : pathLabel a + pathLabel b = pathLabel r + pathLabel s ∨
      pathLabel a + pathLabel b = 2*((N:ℤ)+1) - (pathLabel r + pathLabel s) := by
    unfold High at hh hh';omega
  clear hl hh hl' hh'
  simp only [pathLabel,Fin.ext_iff,Fin.val_rev] at *
  rcases h₁ with h|h <;> rcases h₂ with g|g
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩))
  · exact Or.inr (Or.inl ⟨by omega,by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))

theorem same_test (F : ℝ → ℝ) (hf : ∀ x, F (-x) = F x)
    (hl : Low j r s) (hh : High k r s) (hl' : Low j a b) (hh' : High k a b) :
    F (eigenvalue a - eigenvalue b) - targetMoment a b =
      F (eigenvalue r - eigenvalue s) - targetMoment r s := by
  have hm : targetMoment a b = targetMoment r s := by
    have hs := same_labels hl hh hl' hh'
    clear hl hh hl' hh'
    rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp only [targetMoment,Fin.ext_iff,Fin.val_rev] <;> split_ifs <;> first | rfl | omega
  rw [hm]
  congr 1
  rcases same_labels hl hh hl' hh' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · rw [← neg_sub,hf]
  · rw [eigenvalue_rev,eigenvalue_rev,neg_sub_neg,← neg_sub,hf]
  · rw [eigenvalue_rev,eigenvalue_rev,neg_sub_neg]

theorem probe_negative (hj : 0 < j) (hjk : j < k) (hk : k ≤ N+1)
    (hl : Low j r s) (hh : High k r s) :
    (∑ a : Fin N, ∑ b : Fin N, probe j a b * probe k a b) < 0 := by
  have hf (a b : Fin N) := (two_probes hj hjk hk a b).1
  apply sum_neg' (fun a _ => sum_nonpos (fun b _ => hf a b))
  refine ⟨r,mem_univ _,sum_neg' (fun b _ => hf r b) ⟨s,mem_univ _,?_⟩⟩
  exact mul_neg_of_pos_of_neg ((separates hj (by omega) r s).1.mpr hl)
    ((separates (by omega) hk r s).2.1.mpr hh)

end A60.MomentTest
end

noncomputable section
namespace A60.MomentTest
open Finset Real

variable {N : ℕ} {r s a b : Fin N} {j k : ℤ}

theorem probe_expand (j k : ℤ) (r s : Fin N) :
    probe j r s * probe k r s =
      ∑ u : Fin N, ∑ v : Fin N, test j u * test k v * (projector r u v * projector s u v) := by
  unfold probe
  rw [mul_mul_mul_comm, Fintype.sum_mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  unfold projector
  ring

theorem swap (f : Fin N → Fin N → Fin N → Fin N → ℝ) :
    (∑ r, ∑ s, ∑ u, ∑ v, f r s u v) = ∑ u, ∑ v, ∑ r, ∑ s, f r s u v := by
  let g (p q : Fin N × Fin N) := f p.1 p.2 q.1 q.2
  have h := sum_comm (s:=univ ×ˢ univ) (t:=univ ×ˢ univ) (f:=g)
  simpa only [sum_product,g] using h

def Compatible (N : ℕ) (F : ℝ → ℝ) :=
  ∀ u v : Fin N, (∑ r : Fin N, ∑ s : Fin N,
      F (eigenvalue r - eigenvalue s) * (projector r u v * projector s u v)) = 1 / (N:ℝ)

theorem equations (F : ℝ → ℝ) (h : Compatible N F) (i j : ℤ) :
    (∑ r : Fin N, ∑ s : Fin N, (F (eigenvalue r - eigenvalue s) - targetMoment r s) *
      (probe i r s * probe j r s)) = 0 := by
  simp only [probe_expand,mul_sum]
  rw [swap]
  refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by have := u.isLt;omega)
  have ht := (h u v).trans (sum_target hn u v).symm
  rw [← sub_eq_zero] at ht
  simp only [← sum_sub_distrib,← sub_mul] at ht
  conv_rhs => rw [← mul_zero (test i u * test j v),← ht]
  simp only [mul_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  ring

theorem forced (F : ℝ → ℝ) (hf : ∀ x, F (-x) = F x) (h : Compatible N F) (hrs : r < s) :
    F (eigenvalue r - eigenvalue s) = targetMoment r s := by
  obtain ⟨j,k,hj,hjk,hk,hl,hh⟩ := labels hrs
  have he := equations F h j k
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (F (eigenvalue r-eigenvalue s) - targetMoment r s) *
      (∑ a : Fin N, ∑ b : Fin N, probe j a b * probe k a b) = 0 from ?_)).resolve_right
      (probe_negative hj hjk hk hl hh).ne
  rw [← he]
  simp only [mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases hz : probe j a b * probe k a b = 0
  · rw [hz,mul_zero,mul_zero]
  obtain ⟨hl',hh'⟩ := (two_probes hj hjk hk a b).2 hz
  rw [same_test F hf hl hh hl' hh']

theorem necessary (F : ℝ → ℝ) (hf : ∀ x, F (-x) = F x) (h : Compatible N F) :
    NoCollision N := by
  intro r s a b hrs hab he
  have h₁ := forced F hf h hrs
  have h₂ := forced F hf h hab
  rw [he,h₂,targetMoment,targetMoment,if_neg hrs.ne,if_neg hab.ne] at h₁
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by have := r.isLt;omega)
  split_ifs at h₁ <;> first | omega | simp [hn] at h₁

end A60.MomentTest
end
