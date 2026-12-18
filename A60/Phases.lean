import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Relations among the positive frequencies of a path of order 4p − 1. -/
noncomputable section
namespace A60.FourPrime
open Polynomial

abbrev Mode (p : ℕ) := Fin (2*p-1)

def freq (p : ℕ) (i : Mode p) : ℝ :=
  2 * Real.cos (((i.val : ℝ) + 1) * Real.pi / (4 * p))

def root (p : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / ↑(8*p : ℕ))

def packet {p : ℕ} (c : Mode p → ℤ) : ℤ[X] :=
  ∑ i, C (c i) * (X ^ (i.val + 1) - X ^ (4*p - (i.val+1)))

private lemma factor8 {p : ℕ} (hp : p.Prime) (h : 7 ≤ p) :
    cyclotomic (8*p) ℤ * (X^4+1) = X^(4*p)+1 := by
  have he : cyclotomic 8 ℤ = X^4+1 := by
    have he := cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (n := 2) Nat.prime_two
    norm_num [Finset.sum_range_succ, add_comm] at he
    exact he.trans (add_comm _ _)
  have hd : ¬p ∣ 8 := by
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 8) hd
    interval_cases p
    · exact (by decide : ¬7 ∣ 8) hd
    · exact (by decide : ¬ Nat.Prime 8) hp
  have he' := cyclotomic_expand_eq_cyclotomic_mul hp hd ℤ
  rw [he, map_add, map_one, map_pow, expand_X, ← pow_mul, mul_comm p] at he'
  exact he'.symm

private lemma step4 {p : ℕ} (hp : p.Prime) (h : 7 ≤ p)
    (P : ℤ[X]) (hdeg : P.natDegree ≤ 4*p-1) (hzero : aeval (root p) P = 0)
    (j : ℕ) (hj : j+4 < 4*p) : P.coeff (j+4) = -P.coeff j := by
  have hd : cyclotomic (8*p) ℤ ∣ P := by
    rw [cyclotomic_eq_minpoly (Complex.isPrimitiveRoot_exp (8*p) (by omega)) (by omega)]
    exact minpoly.isIntegrallyClosed_dvd ((Complex.isPrimitiveRoot_exp (8*p) (by omega)).isIntegral (by omega)) hzero
  obtain ⟨Q,hQ⟩ := hd
  have he : P*(X^4+1) = Q*(X^(4*p)+1) := by
    rw [hQ, mul_right_comm, factor8 hp h, mul_comm]
  have hdQ : Q.natDegree ≤ 3 := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    have hd' : (X^(4*p)+1 : ℤ[X]).natDegree = 4*p := by
      rw [natDegree_add_eq_left_of_natDegree_lt (by simp; omega), natDegree_X_pow]
    have hn : (X^(4*p)+1 : ℤ[X]) ≠ 0 := by
      intro hn
      rw [hn, natDegree_zero] at hd'
      omega
    have hu := natDegree_mul_le (p := P) (q := (X^4+1 : ℤ[X]))
    rw [he, natDegree_mul hQ0 hn, hd'] at hu
    have ht : (X^4+1 : ℤ[X]).natDegree ≤ 4 := by compute_degree
    omega
  have hc := congrArg (fun F : ℤ[X] => F.coeff (j+4)) he
  rw [mul_add, mul_one, coeff_add, coeff_mul_X_pow, mul_add, mul_one, coeff_add,
    coeff_mul_X_pow', if_neg (by omega), coeff_eq_zero_of_natDegree_lt (show Q.natDegree < j+4 by omega)] at hc
  exact eq_neg_of_add_eq_zero_left (by linarith)

private lemma root_diff {p : ℕ} (h : 7 ≤ p) (i : Mode p) :
    root p ^ (i.val+1) - root p ^ (4*p-(i.val+1)) = (freq p i : ℂ) := by
  let θ := ((i.val:ℝ)+1)*Real.pi/(4*p)
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have a : root p ^ (i.val+1) = Complex.exp ((θ:ℂ) * Complex.I) := by
    unfold root
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast [θ]
    ring
  have b : root p ^ (4*p-(i.val+1)) = -Complex.exp (-(θ:ℂ) * Complex.I) := by
    unfold root
    rw [← Complex.exp_nat_mul]
    have he : (↑(4*p-(i.val+1) : ℕ):ℂ) * (2 * Real.pi * Complex.I / ↑(8*p : ℕ)) =
        Real.pi * Complex.I + -(θ:ℂ) * Complex.I := by
      push_cast [Nat.cast_sub (show i.val+1 ≤ 4*p by omega), θ]
      field_simp
      ring
    rw [he, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
  rw [a, b, sub_neg_eq_add, ← Complex.two_cos]
  simp [freq, θ, Complex.ofReal_cos]

private lemma packet_eval {p : ℕ} (h : 7 ≤ p) (c : Mode p → ℤ)
    (hc : (∑ i, (c i:ℝ) * freq p i) = 0) : aeval (root p) (packet c) = 0 := by
  simp only [packet, map_sum, map_mul, map_sub, map_pow, aeval_X, aeval_C, root_diff h]
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
    Complex.ofReal_zero, algebraMap_int_eq, Int.coe_castRingHom] using congrArg Complex.ofReal hc

private lemma packet_deg {p : ℕ} (c : Mode p → ℤ) : (packet c).natDegree ≤ 4*p-1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  refine (natDegree_C_mul_le ..).trans (natDegree_sub_le .. |>.trans ?_)
  rw [natDegree_X_pow, natDegree_X_pow]
  omega

private lemma packet_low {p : ℕ} (c : Mode p → ℤ) (i : Mode p) :
    (packet c).coeff (i.val+1) = c i := by
  simp only [packet, finsetSum_coeff, coeff_C_mul, coeff_sub, coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl, if_neg (by omega)]
    ring
  · intro j _ hj
    have hji : j.val ≠ i.val := fun e => hj (Fin.ext e)
    have hi := i.isLt
    have hj' := j.isLt
    rw [if_neg (by omega), if_neg (by omega)]
    ring
  · simp

private lemma packet_ref {p : ℕ} (c : Mode p → ℤ) (i : Mode p) :
    (packet c).coeff (4*p-(i.val+1)) = -c i := by
  simp only [packet, finsetSum_coeff, coeff_C_mul, coeff_sub, coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · rw [if_neg (by omega), if_pos rfl]
    ring
  · intro j _ hj
    have hji : j.val ≠ i.val := fun e => hj (Fin.ext e)
    have hi := i.isLt
    have hj' := j.isLt
    rw [if_neg (by omega), if_neg (by omega)]
    ring
  · simp

/-- Sign convention for the odd labels 1,3,5,7 modulo eight. -/
def plus (r : ℕ) : Prop := r % 8 = 1 ∨ r % 8 = 7
instance (r : ℕ) : Decidable (plus r) := by unfold plus; infer_instance

theorem relations {p : ℕ} (hp : p.Prime) (h : 7 ≤ p) (c : Mode p → ℤ)
    (hc : (∑ i, (c i:ℝ) * freq p i) = 0) :
    ∃ a : ℤ, ∀ i, c i = if i.val % 2 = 0 then
      (if plus (i.val+1) then a else -a) else 0 := by
  let f := (packet c).coeff
  have hs := step4 hp h _ (packet_deg c) (packet_eval h c hc)
  have h8 : ∀ j, j < 4*p → f j = f (j%8) := by
    intro j hj
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hlt : j < 8
      · rw [Nat.mod_eq_of_lt hlt]
      have e1 : f j = -f (j-4) := by simpa only [Nat.sub_add_cancel (by omega : 4 ≤ j)] using hs (j-4) (by omega)
      have e2 : f (j-4) = -f (j-8) := by
        simpa only [show j - 8 + 4 = j - 4 by omega] using hs (j-8) (by omega)
      rw [e1, e2, neg_neg, ih (j-8) (by omega) (by omega), show (j-8)%8 = j%8 by omega]
  have ho := hp.odd_of_ne_two (by omega)
  obtain ⟨l,hl⟩ := ho
  have href (i : Mode p) : f ((4*p-(i.val+1))%8) = -f (i.val+1) := by
    rw [← h8 _ (by omega)]
    simp only [f,packet_ref,packet_low]
  have h3 : f 3 = - f 1 := by
    have hi := href ⟨0,by omega⟩
    change f ((4*p-1)%8) = -f 1 at hi
    rwa [show (4*p-1)%8 = 3 by omega] at hi
  have h2 : f 2 = 0 := by
    have hi := href ⟨1,by omega⟩
    change f ((4*p-2)%8) = -f 2 at hi
    rw [show (4*p-2)%8 = 2 by omega] at hi
    omega
  have h0 : f 0 = 0 := by
    simp only [f, packet, finsetSum_coeff, coeff_C_mul, coeff_sub, coeff_X_pow]
    exact Finset.sum_eq_zero fun i _ => by rw [if_neg (by omega), if_neg (by omega)]; ring
  have h4 : f 4 = -f 0 := hs 0 (by omega)
  have h5 : f 5 = -f 1 := hs 1 (by omega)
  have h6 : f 6 = -f 2 := hs 2 (by omega)
  have h7 : f 7 = -f 3 := hs 3 (by omega)
  refine ⟨f 1, fun i => ?_⟩
  have hi := i.isLt
  rw [← packet_low c i, show (packet c).coeff (i.val+1) = f ((i.val+1)%8) from h8 _ (by omega)]
  have hu : (i.val+1)%8 < 8 := Nat.mod_lt _ (by decide)
  by_cases he : i.val % 2 = 0
  · rw [if_pos he]
    by_cases hg : plus (i.val+1)
    · rw [if_pos hg]
      rcases hg with e|e <;> rw [e]
      omega
    · rw [if_neg hg]
      unfold plus at hg
      have hh : (i.val+1)%8 = 3 ∨ (i.val+1)%8 = 5 := by omega
      rcases hh with e|e <;> rw [e] <;> omega
  · rw [if_neg he]
    generalize hx : (i.val+1)%8 = x at hu ⊢
    interval_cases x <;> omega

end A60.FourPrime
end

/-! A uniform permutation of a finite list, and the first two moments of a
balanced real sign vector with constrained product. -/
noncomputable section
namespace A60.FourPrime
open scoped BigOperators Classical

abbrev Perm (p : ℕ) := Equiv.Perm (Fin p)
variable {p : ℕ}

def avg {α : Type} [Fintype α] (f : α → ℂ) : ℂ := (∑ a, f a) / Fintype.card α

lemma avg_reindex {α : Type} [Fintype α] (f : α → ℂ) (e : Equiv.Perm α) :
    avg (fun a => f (e a)) = avg f := by simp only [avg, Equiv.sum_comp]

@[simp] lemma avg_const {α : Type} [Fintype α] [Nonempty α] (c : ℂ) :
    avg (fun _ : α => c) = c := by
  simp only [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

lemma avg_mul {α : Type} [Fintype α] (f : α → ℂ) (c : ℂ) :
    avg (fun a => f a * c) = avg f * c := by rw [avg, avg, ← Finset.sum_mul, mul_div_right_comm]

lemma avg_sum {α ι : Type} [Fintype α] [Fintype ι] (f : α → ι → ℂ) :
    (∑ i, avg (fun a => f a i)) = avg (fun a => ∑ i, f a i) := by
  simp only [avg, ← Finset.sum_div]
  rw [Finset.sum_comm]

lemma avg_slot (b : Fin p → ℂ) (i : Fin p) :
    avg (fun σ : Perm p => b (σ i)) = (∑ j, b j) / p := by
  have hi := i.isLt
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he (j : Fin p) :
      avg (fun σ : Perm p => b (σ i)) = avg (fun σ : Perm p => b (σ j)) := by
    rw [← avg_reindex (fun σ : Perm p => b (σ i)) (Equiv.mulRight (Equiv.swap i j))]
    simp
  apply (eq_div_iff_mul_eq hp).2
  rw [mul_comm]
  calc
    _ = ∑ _j : Fin p, avg (fun σ : Perm p => b (σ i)) := by simp
    _ = ∑ j : Fin p, avg (fun σ : Perm p => b (σ j)) := Finset.sum_congr rfl fun j _ => he j
    _ = _ := by rw [avg_sum (fun (σ : Perm p) j => b (σ j))]; simp only [Equiv.sum_comp, avg_const]

lemma avg_pair (b : Fin p → ℂ) (hb : ∀ i, b i * b i = 1)
    (i j : Fin p) (hij : i ≠ j) :
    avg (fun σ : Perm p => b (σ i) * b (σ j)) =
      ((∑ r, b r)^2 - p) / ((p:ℂ) * (p-1)) := by
  let f (r : Fin p) := avg (fun σ : Perm p => b (σ i) * b (σ r))
  have he (r : Fin p) : f r = if r = i then 1 else f j := by
    split_ifs with hr
    · subst r
      simp [f,hb]
    unfold f
    rw [← avg_reindex (fun σ : Perm p => b (σ i) * b (σ r)) (Equiv.mulRight (Equiv.swap r j))]
    simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm hr) hij]
  have hs : (∑ r, f r) = 1 + ((p:ℂ)-1) * f j := by
    have hd (r : Fin p) : f r = (if r = i then 1 - f j else 0) + f j := by
      conv => lhs; rw [he]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun r _ => hd r)]
    rw [Finset.sum_add_distrib]
    simp
    ring
  have hs' : (∑ r, f r) = ((∑ r, b r) / p) * (∑ r, b r) := by
    unfold f
    rw [avg_sum (fun (σ : Perm p) r => b (σ i) * b (σ r))]
    simp only [← Finset.mul_sum, Equiv.sum_comp, avg_mul, avg_slot]
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (p:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : p ≠ 1))
  rw [hs] at hs'
  change f j = _
  field_simp at hs' ⊢
  linear_combination hs'

end A60.FourPrime
end

noncomputable section
namespace A60.FourPrime
open scoped Classical

/-- A finite law specified by its expectation, retaining the finite convex
combination as a witness. -/
structure Law (X : Type) where
  E : (X → ℂ) → ℂ
  finite : ∃ (n : ℕ) (x : Fin n → X) (w : Fin n → ℝ),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ ∀ f, E f = ∑ i, (w i:ℂ) * f (x i)

namespace Law

variable {X Y : Type}

def draw {α : Type} [Fintype α] [Nonempty α] (b : α → X) : Law X where
  E f := avg (fun i => f (b i))
  finite := by
    let e := (Fintype.equivFin α).symm
    have ha : 0 < Fintype.card α := Fintype.card_pos
    refine ⟨_, b ∘ e, fun _ => (Fintype.card α : ℝ)⁻¹, fun _ => by positivity, ?_, ?_⟩
    · simp [ne_of_gt ha]
    intro f
    simp only [avg, Function.comp_apply, Complex.ofReal_inv, Complex.ofReal_natCast,
      ← Finset.mul_sum, div_eq_inv_mul]
    rw [e.sum_comp (fun a => f (b a))]

def mix (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (u v : Law X) : Law X where
  E f := a * u.E f + b * v.E f
  finite := by
    obtain ⟨m,x,w,hw,hm,hx⟩ := u.finite
    obtain ⟨n,y,t,ht,hn,hy⟩ := v.finite
    let I := Fin m ⊕ Fin n
    let e := (Fintype.equivFin I).symm
    let z := Sum.elim x y
    let r := Sum.elim (fun i => a * w i) (fun j => b * t j)
    refine ⟨_, z ∘ e, r ∘ e, ?_, ?_, ?_⟩
    · intro i
      change 0 ≤ r (e i)
      cases e i with
      | inl k => exact mul_nonneg ha (hw k)
      | inr k => exact mul_nonneg hb (ht k)
    · rw [show (∑ i, (r ∘ e) i) = ∑ i, r i from e.sum_comp r, Fintype.sum_sum_type]
      simpa [r, ← Finset.mul_sum, hm, hn] using hab
    intro f
    rw [show (∑ i, ((r ∘ e) i : ℂ) * f ((z ∘ e) i)) =
      ∑ i, (r i:ℂ) * f (z i) from e.sum_comp (fun i => (r i:ℂ) * f (z i)), Fintype.sum_sum_type]
    simp [z,r,hx,hy, Finset.mul_sum, mul_assoc]

def pair (u : Law X) (v : Law Y) : Law (X × Y) where
  E f := u.E (fun x => v.E (fun y => f (x,y)))
  finite := by
    obtain ⟨m,x,w,hw,hm,hx⟩ := u.finite
    obtain ⟨n,y,t,ht,hn,hy⟩ := v.finite
    let I := Fin m × Fin n
    let e := (Fintype.equivFin I).symm
    let z (i : I) := (x i.1,y i.2)
    let r (i : I) := w i.1 * t i.2
    refine ⟨_, z ∘ e, r ∘ e, fun i => mul_nonneg (hw _) (ht _), ?_, ?_⟩
    · rw [show (∑ i, (r ∘ e) i) = ∑ i, r i from e.sum_comp r, Fintype.sum_prod_type]
      simp [r, ← Finset.mul_sum, hm, hn]
    intro f
    rw [show (∑ i, ((r ∘ e) i : ℂ) * f ((z ∘ e) i)) =
      ∑ i, (r i:ℂ) * f (z i) from e.sum_comp (fun i => (r i:ℂ) * f (z i)), Fintype.sum_prod_type]
    simp [z,r,hx,hy, Finset.mul_sum, mul_assoc]

@[simp] theorem const (u : Law X) (c : ℂ) : u.E (fun _ => c) = c := by
  obtain ⟨_,_,_,_,hm,hx⟩ := u.finite
  rw [hx, ← Finset.sum_mul, ← Complex.ofReal_sum, hm, Complex.ofReal_one, one_mul]

theorem scale (u : Law X) (f : X → ℂ) (c : ℂ) :
    u.E (fun x => f x * c) = u.E f * c := by
  obtain ⟨_,_,_,_,_,hx⟩ := u.finite
  simp only [hx, Finset.sum_mul, mul_assoc]

end Law
end A60.FourPrime
end

/-! The balanced sign ensemble. -/
noncomputable section
namespace A60.FourPrime
open scoped Classical
variable {p : ℕ}

/-- A real sign configuration with product one. -/
structure Signs (p : ℕ) where
  z : Fin p → ℂ
  sq : ∀ i, z i * z i = 1
  prod : ∏ i, z i = 1

lemma sign_cases {x : ℂ} (h : x*x = 1) : x = 1 ∨ x = -1 := by
  exact sq_eq_one_iff.mp (by rwa [pow_two])

lemma sign_norm {x : ℂ} (h : x*x = 1) : ‖x‖ = 1 := by
  rcases sign_cases h with h|h <;> simp [h]

lemma sign_conj {x : ℂ} (h : x*x = 1) : star x = x := by
  rcases sign_cases h with h|h <;> simp [h]

private def raw (p k : ℕ) (i : Fin p) : ℂ := if i.val < k then -1 else 1

private lemma cutoff (k : ℕ) (hk : k ≤ p) :
    (Finset.univ.filter (fun i : Fin p => i.val < k)).card = k := by
  have he : (Finset.univ.filter (fun i : Fin p => i.val < k)).image Fin.val =
      Finset.range k := by
    ext i
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨j,hj,he⟩ => he ▸ hj, fun hi => ⟨⟨i, by omega⟩, hi, rfl⟩⟩
  simpa only [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] using
    congrArg Finset.card he

private lemma raw_sum {k : ℕ} (hk : k ≤ p) :
    (∑ i, raw p k i) = (p:ℂ) - 2*k := by
  have he (i : Fin p) : raw p k i = 1 - (if i.val < k then 2 else 0) := by
    unfold raw
    split <;> norm_num
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    cutoff _ hk]
  simp
  ring

private lemma raw_prod {k : ℕ} (hk : k ≤ p) :
    (∏ i, raw p k i) = (-1:ℂ)^k := by
  unfold raw
  rw [← Finset.prod_filter, Finset.prod_const, cutoff _ hk]

def row (ho : Odd p) (k : ℕ) (hk : k ≤ p) (σ : Perm p) : Signs p where
  z i := (-1:ℂ)^k * raw p k (σ i)
  sq i := by
    have h : ((-1:ℂ)^k)^2 = 1 := by rw [← pow_mul, mul_comm k, pow_mul]; simp
    unfold raw
    split <;> linear_combination h
  prod := by
    rw [Finset.prod_mul_distrib, Equiv.prod_comp, raw_prod hk, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm k, pow_mul, ho.neg_one_pow]
    rw [← pow_add, ← two_mul, pow_mul]
    simp

def signedLaw (ho : Odd p) (hp : 7 ≤ p) : Law (Signs p) :=
  Law.mix (3/4) (1/4) (by norm_num) (by norm_num) (by norm_num)
    (Law.draw (row ho (p/2) (by omega))) (Law.draw (row ho (p/2+2) (by omega)))

def corr (p : ℕ) : ℝ := ((p:ℝ)-3)/(p*(p-1))

private lemma row_sum (ho : Odd p) (k : ℕ) (hk : k ≤ p) :
    (∑ i, (row ho k hk 1).z i) = (-1:ℂ)^k * ((p:ℂ) - 2*k) := by
  simp only [row, Equiv.Perm.one_apply, ← Finset.mul_sum, raw_sum hk]

theorem signed_mean (ho : Odd p) (hp : 7 ≤ p) (i : Fin p) :
    (signedLaw ho hp).E (fun x => x.z i) = 0 := by
  have he (k : ℕ) (hk : k ≤ p) :
      avg (fun σ : Perm p => (row ho k hk σ).z i) = (-1:ℂ)^k * ((p:ℂ) - 2*k) / p := by
    rw [← row_sum ho k hk, ← avg_slot _ i]
    rfl
  have ht : (p:ℂ) = 2 * ((p/2:ℕ):ℂ) + 1 := by
    exact_mod_cast (by obtain ⟨_,_⟩ := ho; omega : p = 2*(p/2)+1)
  simp only [signedLaw, Law.mix, Law.draw, he, pow_add]
  push_cast
  rw [ht]
  ring

theorem signed_cross (ho : Odd p) (hp : 7 ≤ p) (i j : Fin p) (hij : i ≠ j) :
    (signedLaw ho hp).E (fun x => x.z i * x.z j) = -(corr p : ℂ) := by
  have he (k : ℕ) (hk : k ≤ p) :
      avg (fun σ : Perm p => (row ho k hk σ).z i * (row ho k hk σ).z j) =
      (((p:ℂ) - 2*k)^2 - p) / ((p:ℂ)*(p-1)) := by
    have hh := avg_pair _ (row ho k hk 1).sq i j hij
    rw [row_sum, mul_pow, ← pow_mul, mul_comm k, pow_mul, neg_one_sq, one_pow, one_mul] at hh
    exact hh
  have ht : (p:ℂ) = 2 * ((p/2:ℕ):ℂ) + 1 := by
    exact_mod_cast (by obtain ⟨_,_⟩ := ho; omega : p = 2*(p/2)+1)
  simp only [signedLaw, Law.mix, Law.draw, he, corr]
  push_cast
  rw [ht]
  ring

end A60.FourPrime
end

/-! A second ensemble. One coordinate is real and the rest are imaginary.
A common correction to independent signs enforces product one. -/
noncomputable section
namespace A60.FourPrime
open Complex (I)
open scoped Classical
variable {p : ℕ}

def turn (b : Bool) (z : ℂ) : ℂ := if b then z else star z

lemma turn_sign (b : Bool) {z : ℂ} (hz : z*z = 1) : turn b z = z := by
  simp [turn,sign_conj hz]

lemma turn_mul (b : Bool) (u v : ℂ) : turn b (u*v) = turn b u * turn b v := by
  cases b <;> simp [turn,star_mul']

lemma turn_turn (b c : Bool) (u : ℂ) : turn b (turn c u) = turn (b == c) u := by
  cases b <;> cases c <;> simp [turn]

lemma turn_norm (b : Bool) (u : ℂ) : ‖turn b u‖ = ‖u‖ := by
  cases b <;> simp [turn]

abbrev Coins (p : ℕ) := Fin p → Bool

def flipAt (i : Fin p) : Equiv.Perm (Coins p) :=
  Function.Involutive.toPerm (fun s j => if j = i then !(s j) else s j)
    (by intro s; funext j; by_cases h : j = i <;> simp [h])

def coin (s : Coins p) (i : Fin p) : ℂ := if s i then 1 else -1

lemma coin_sq (s : Coins p) (i : Fin p) : coin s i * coin s i = 1 := by
  unfold coin
  split <;> norm_num

lemma prod_sq (s : Coins p) : (∏ j, coin s j) * (∏ j, coin s j) = 1 := by
  simp only [← Finset.prod_mul_distrib, coin_sq, Finset.prod_const_one]

lemma flipped (s : Coins p) (i j : Fin p) :
    coin (flipAt i s) j = (if j = i then -1 else 1) * coin s j := by
  change (if (if j = i then !(s j) else s j) then (1:ℂ) else -1) = _
  unfold coin
  by_cases h : j = i <;> cases e : s j <;> simp [h] at e ⊢

def balanced (s : Coins p) (i : Fin p) := coin s i * ∏ j, coin s j

lemma balanced_sq (s : Coins p) (i : Fin p) : balanced s i * balanced s i = 1 := by
  rw [balanced, mul_mul_mul_comm, coin_sq, prod_sq, one_mul]

lemma balanced_prod (ho : Odd p) (s : Coins p) : (∏ i, balanced s i) = 1 := by
  unfold balanced
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rcases sign_cases (prod_sq s) with e|e
  · simp [e]
  · rw [e, ho.neg_one_pow]; norm_num

lemma balanced_mean (hp : 7 ≤ p) (i : Fin p) :
    avg (fun s : Coins p => balanced s i) = 0 := by
  obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card
    (α := Fin p) (by rw [Fintype.card_fin]; omega) i
  have he (s : Coins p) : balanced (flipAt j s) i = - balanced s i := by
    simp only [balanced, flipped, if_neg (Ne.symm hj), Finset.prod_mul_distrib]
    simp
  have ht := avg_reindex (fun s => balanced s i) (flipAt j)
  simp only [he, avg, Finset.sum_neg_distrib, neg_div] at ht
  unfold avg
  linear_combination -ht / 2

lemma balanced_cross (i j : Fin p) (hij : i ≠ j) :
    avg (fun s : Coins p => balanced s i * balanced s j) = 0 := by
  have hx (s : Coins p) : balanced s i * balanced s j = coin s i * coin s j := by
    rw [balanced, balanced, mul_mul_mul_comm, prod_sq, mul_one]
  simp only [hx]
  have ht := avg_reindex (fun s => coin s i * coin s j) (flipAt i)
  simp only [flipped, if_true, if_neg (Ne.symm hij), one_mul, neg_mul, avg,
    Finset.sum_neg_distrib, neg_div] at ht
  unfold avg
  linear_combination -ht / 2

def mask (k i : Fin p) : ℂ := if i = k then I^(p-1) else I

lemma mask_norm (k i : Fin p) : ‖mask k i‖ = 1 := by
  unfold mask
  split <;> simp [norm_pow]

lemma mask_real (ho : Odd p) : (I^(p-1)) * (I^(p-1)) = 1 := by
  obtain ⟨n, hn⟩ := ho
  rw [show p-1 = 2*n by omega, pow_mul, Complex.I_sq, ← pow_add, ← two_mul, pow_mul]
  simp

lemma mask_prod (ho : Odd p) (k : Fin p) : ∏ i, mask k i = 1 := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  have he : (∏ i ∈ Finset.univ.erase k, mask k i) = I^(p-1) := by
    rw [Finset.prod_congr rfl (f := mask k) (g := fun _ => I)
      (fun i hi => if_neg (Finset.mem_erase.mp hi).1 : ∀ i ∈ Finset.univ.erase k, mask k i = I)]
    simp [Finset.card_erase_of_mem]
  rw [he, mask, if_pos rfl, mask_real ho]

def diag (p : ℕ) : ℝ := (2 - (p:ℝ)) / p

lemma mask_diag (ho : Odd p) (b : Bool) (i : Fin p) :
    avg (fun k => turn b (mask k i) * turn b (mask k i)) = (diag p : ℂ) := by
  have he (k : Fin p) : turn b (mask k i) * turn b (mask k i) =
      (if i = k then 2 else 0) - 1 := by
    unfold mask
    by_cases h : i = k
    · rw [if_pos h, if_pos h, turn_sign b (mask_real ho), mask_real ho]
      norm_num
    · rw [if_neg h, if_neg h]
      cases b <;> simp [turn]
  simp only [he, avg, Finset.sum_sub_distrib, Fintype.sum_ite_eq, Finset.sum_const,
    Finset.card_univ,Fintype.card_fin, nsmul_eq_mul, mul_one, diag]
  push_cast
  rfl

end A60.FourPrime
end

/-! A product-one block for odd labels and a block with a fixed reference
coordinate for even labels. -/
noncomputable section
namespace A60.FourPrime
open scoped Classical
variable {p : ℕ}

def Law.map {X Y : Type} (u : Law X) (g : X → Y) : Law Y where
  E f := u.E (fun x => f (g x))
  finite := by
    obtain ⟨n,x,w,hw,hm,hx⟩ := u.finite
    exact ⟨n, g ∘ x, w, hw, hm, fun f => hx (f ∘ g)⟩

structure Block (p : ℕ) (o : Bool) where
  z : Fin p → ℂ
  norm : ∀ i, ‖z i‖ = 1
  prod : o = true → ∏ i, z i = 1

def anchor (hp : 7 ≤ p) : Fin p := ⟨0,by omega⟩

def realBlock (hp : 7 ≤ p) (o : Bool) (x : Signs p) : Block p o where
  z i := x.z i * (if o then 1 else x.z (anchor hp))
  norm i := by rw [norm_mul, sign_norm (x.sq i)]; split <;> simp [sign_norm (x.sq _)]
  prod e := by simp [e, x.prod]

def imagBlock (ho : Odd p) (o : Bool) (a : Fin p × Coins p) : Block p o where
  z i := balanced a.2 i * mask a.1 i
  norm i := by rw [norm_mul, sign_norm (balanced_sq _ _), mask_norm, one_mul]
  prod _ := by rw [Finset.prod_mul_distrib, balanced_prod ho, mask_prod ho, one_mul]

def realLaw (ho : Odd p) (hp : 7 ≤ p) (o : Bool) :=
  (signedLaw ho hp).map (realBlock hp o)

def imagLaw (ho : Odd p) (hp : 7 ≤ p) (o : Bool) : Law (Block p o) :=
  let : NeZero p := ⟨by omega⟩
  ((Law.draw (id : Fin p → Fin p)).pair (Law.draw (id : Coins p → Coins p))).map
    (imagBlock ho o)

lemma real_val (hp : 7 ≤ p) (o b : Bool) (x : Signs p) (i : Fin p) :
    turn b ((realBlock hp o x).z i) = x.z i * (if o then 1 else x.z (anchor hp)) := by
  apply turn_sign
  simp only [realBlock]
  rw [mul_mul_mul_comm, x.sq, one_mul]
  split <;> simp [x.sq]

lemma real_mean (ho : Odd p) (hp : 7 ≤ p) (o b : Bool) (i : Fin p)
    (hi : o = false → i ≠ anchor hp) :
    (realLaw ho hp o).E (fun x => turn b (x.z i)) = if o then 0 else -(corr p : ℂ) := by
  simp only [realLaw,Law.map,real_val]
  cases o
  · exact signed_cross ho hp i _ (hi rfl)
  · simp [signed_mean ho hp]

lemma real_pair (ho : Odd p) (hp : 7 ≤ p) (o b c : Bool) (i j : Fin p) :
    (realLaw ho hp o).E (fun x => turn b (x.z i) * turn c (x.z j)) =
      if i = j then 1 else -(corr p : ℂ) := by
  have he (x : Signs p) :
      turn b ((realBlock hp o x).z i) * turn c ((realBlock hp o x).z j) = x.z i * x.z j := by
    rw [real_val, real_val, mul_mul_mul_comm]
    split <;> simp [x.sq]
  simp only [realLaw, Law.map, he]
  split_ifs with hij
  · subst j
    simp [Signs.sq]
  exact signed_cross ho hp i j hij

lemma imag_val (ho : Odd p) (o b : Bool) (k : Fin p) (s : Coins p) (i : Fin p) :
    turn b ((imagBlock ho o (k,s)).z i) = balanced s i * turn b (mask k i) := by
  simp only [imagBlock, turn_mul, turn_sign b (balanced_sq _ _)]

lemma imag_mean (ho : Odd p) (hp : 7 ≤ p) (o b : Bool) (i : Fin p) :
    (imagLaw ho hp o).E (fun x => turn b (x.z i)) = 0 := by
  let : NeZero p := ⟨by omega⟩
  simp only [imagLaw,Law.map,Law.pair,Law.draw,id_eq,imag_val,avg_mul,balanced_mean hp,zero_mul,
    avg_const]

lemma imag_diag (ho : Odd p) (hp : 7 ≤ p) (o b : Bool) (i : Fin p) :
    (imagLaw ho hp o).E (fun x => turn b (x.z i) * turn b (x.z i)) = (diag p : ℂ) := by
  have he (k : Fin p) (s : Coins p) :
      turn b ((imagBlock ho o (k,s)).z i) * turn b ((imagBlock ho o (k,s)).z i) =
        turn b (mask k i) * turn b (mask k i) := by
    rw [imag_val, mul_mul_mul_comm, balanced_sq, one_mul]
  simp only [imagLaw,Law.map,Law.pair,Law.draw,id_eq,he,avg_const,mask_diag ho]

lemma imag_cross (ho : Odd p) (hp : 7 ≤ p) (o b c : Bool) (i j : Fin p) (hij : i ≠ j) :
    (imagLaw ho hp o).E (fun x => turn b (x.z i) * turn c (x.z j)) = 0 := by
  let : NeZero p := ⟨by omega⟩
  have he (k : Fin p) (s : Coins p) :
      turn b ((imagBlock ho o (k,s)).z i) * turn c ((imagBlock ho o (k,s)).z j) =
        (balanced s i * balanced s j) * (turn b (mask k i) * turn c (mask k j)) := by
    rw [imag_val, imag_val, mul_mul_mul_comm]
  simp only [imagLaw,Law.map,Law.pair,Law.draw,id_eq,he,avg_mul,balanced_cross i j hij,zero_mul,
    avg_const]

end A60.FourPrime
end

/-! The same mixture in each block gives the same strict stretch. -/
noncomputable section
namespace A60.FourPrime
variable {p : ℕ}

def den (p : ℕ) : ℝ := 2*(p:ℝ)^2 - 3*p - 1
def a (p : ℕ) : ℝ := ((p:ℝ)-2)*(p-1)/den p
def b (p : ℕ) : ℝ := ((p:ℝ)^2-3)/den p
def delta (p : ℕ) : ℝ := ((p:ℝ)-2)*(p-3)/(p*den p)

lemma den_pos (hp : 7 ≤ p) : 0 < den p := by
  have h : (7:ℝ) ≤ p := by exact_mod_cast hp
  unfold den
  nlinarith

lemma weights (hp : 7 ≤ p) : 0 ≤ a p ∧ 0 ≤ b p ∧ a p + b p = 1 := by
  have h : (7:ℝ) ≤ p := by exact_mod_cast hp
  have hd := den_pos hp
  unfold a b
  refine ⟨div_nonneg (mul_nonneg (by linarith) (by linarith)) hd.le,
    div_nonneg (by nlinarith) hd.le, ?_⟩
  rw [← add_div, div_eq_one_iff_eq hd.ne']
  unfold den
  ring

lemma stretch (hp : 7 ≤ p) : 1 < delta p * (4*(p:ℝ)-1) := by
  have h : (7:ℝ) ≤ p := by exact_mod_cast hp
  have hd := den_pos hp
  have hx : 0 < (p:ℝ) := by linarith
  rw [delta, div_mul_eq_mul_div, lt_div_iff₀ (mul_pos hx hd)]
  unfold den
  have hx' : 0 ≤ (p:ℝ)-7 := by linarith
  linarith only [show 0 ≤ 2*((p:ℝ)-7)^3 + 24*(p-7)^2 + 72*(p-7) by positivity]

lemma real_delta (hp : 7 ≤ p) : a p * corr p = delta p := by
  have h : (7:ℝ) ≤ p := by exact_mod_cast hp
  have hd := den_pos hp
  have hx : 0 < (p:ℝ) := by linarith
  unfold a corr delta
  have hu : 0 < (p:ℝ)-1 := by linarith
  rw [div_mul_div_comm, div_eq_div_iff (mul_pos hd (mul_pos hx hu)).ne' (mul_pos hx hd).ne']
  ring

lemma diag_delta (hp : 7 ≤ p) : a p + b p * diag p = -delta p := by
  have h : (7:ℝ) ≤ p := by exact_mod_cast hp
  have hd := den_pos hp
  have hx : 0 < (p:ℝ) := by linarith
  unfold a b diag delta
  field_simp
  ring

def blockLaw (ho : Odd p) (hp : 7 ≤ p) (o : Bool) : Law (Block p o) :=
  Law.mix (a p) (b p) (weights hp).1 (weights hp).2.1 (weights hp).2.2
    (realLaw ho hp o) (imagLaw ho hp o)

theorem block_mean (ho : Odd p) (hp : 7 ≤ p) (o u : Bool) (i : Fin p)
    (hi : o = false → i ≠ anchor hp) :
    (blockLaw ho hp o).E (fun x => turn u (x.z i)) =
      if o then 0 else -(delta p : ℂ) := by
  simp only [blockLaw,Law.mix,real_mean ho hp o u i hi,imag_mean,mul_zero,add_zero]
  cases o <;> simp [← real_delta hp]

theorem block_diag (ho : Odd p) (hp : 7 ≤ p) (o u : Bool) (i : Fin p) :
    (blockLaw ho hp o).E (fun x => turn u (x.z i) * turn u (x.z i)) = -(delta p : ℂ) := by
  simp only [blockLaw,Law.mix,real_pair,if_true,mul_one,imag_diag]
  exact_mod_cast diag_delta hp

theorem block_cross (ho : Odd p) (hp : 7 ≤ p) (o u v : Bool) (i j : Fin p) (hij : i ≠ j) :
    (blockLaw ho hp o).E (fun x => turn u (x.z i) * turn v (x.z j)) = -(delta p : ℂ) := by
  simp only [blockLaw,Law.mix,real_pair,if_neg hij,imag_cross ho hp o u v i j hij,mul_zero,add_zero]
  simp [← real_delta hp]

end A60.FourPrime
end

/-! Matching all characters, including the relation among odd mode labels. -/
noncomputable section
namespace A60.FourPrime
variable {p : ℕ}

abbrev Sample (p : ℕ) := Block p true × Block p false

def law (ho : Odd p) (hp : 7 ≤ p) :=
  (blockLaw ho hp true).pair (blockLaw ho hp false)

def slot (i : Mode p) : Fin p :=
  ⟨i.val / 2 + i.val % 2, by have := i.isLt; omega⟩

lemma slot_ne (i j : Mode p) (h : i.val % 2 = j.val % 2) (hne : i ≠ j) :
    slot i ≠ slot j := by
  intro he
  apply hne
  have := congrArg Fin.val he
  simp only [slot] at this
  exact Fin.ext (by omega)

def orient (i : Mode p) := decide (plus (i.val + 1))

def val (x : Sample p) (i : Mode p) : ℂ :=
  if i.val % 2 = 0 then turn (orient i) (x.1.z (slot i)) else x.2.z (slot i)

def phase (x : Sample p) (i : Mode p) : Circle :=
  ⟨val x i, mem_sphere_zero_iff_norm.mpr (by
    unfold val
    split <;> simp only [turn_norm,Block.norm])⟩

lemma val_odd (x : Sample p) (i : Mode p) (hi : i.val % 2 = 0) (u : Bool) :
    turn u (val x i) = turn (u == orient i) (x.1.z (slot i)) := by
  rw [val, if_pos hi, turn_turn]

lemma val_even (x : Sample p) (i : Mode p) (hi : i.val % 2 ≠ 0) (u : Bool) :
    turn u (val x i) = turn u (x.2.z (slot i)) := by
  rw [val, if_neg hi]

lemma Law.left {X Y : Type} (u : Law X) (v : Law Y) (f : X → ℂ) :
    (u.pair v).E (fun x => f x.1) = u.E f := by simp [Law.pair]

lemma Law.right {X Y : Type} (u : Law X) (v : Law Y) (f : Y → ℂ) :
    (u.pair v).E (fun x => f x.2) = v.E f := by simp [Law.pair]

lemma Law.split {X Y : Type} (u : Law X) (v : Law Y) (f : X → ℂ) (g : Y → ℂ) :
    (u.pair v).E (fun x => f x.1 * g x.2) = u.E f * v.E g := by
  have hs (x : X) : v.E (fun y => f x * g y) = f x * v.E g := by
    simp_rw [mul_comm (f x)]
    exact v.scale _ _
  simp only [Law.pair,hs,Law.scale]

theorem phase_mean (ho : Odd p) (hp : 7 ≤ p) (i : Mode p) (u : Bool) :
    (law ho hp).E (fun x => turn u (val x i)) =
      if i.val % 2 = 0 then 0 else -(delta p:ℂ) := by
  by_cases hi : i.val % 2 = 0
  · simp only [law,val_odd _ i hi,if_pos hi]
    rw [Law.left _ _ (fun y : Block p true => turn (u == orient i) (y.z (slot i)))]
    exact block_mean ho hp true _ _ (by simp)
  · simp only [law,val_even _ i hi,if_neg hi]
    rw [Law.right _ _ (fun y : Block p false => turn u (y.z (slot i)))]
    apply block_mean ho hp false
    intro _ he
    have := congrArg Fin.val he
    simp only [slot,anchor] at this
    omega

theorem phase_diag (ho : Odd p) (hp : 7 ≤ p) (i : Mode p) (u : Bool) :
    (law ho hp).E (fun x => turn u (val x i) * turn u (val x i)) = -(delta p:ℂ) := by
  by_cases hi : i.val % 2 = 0
  · simp only [law,val_odd _ i hi,Law.pair,Law.const]
    exact block_diag ho hp true _ _
  · simp only [law,val_even _ i hi,Law.pair,Law.const]
    exact block_diag ho hp false _ _

lemma phase_mixed (ho : Odd p) (hp : 7 ≤ p) (i j : Mode p) (u v : Bool)
    (hi : i.val % 2 = 0) (hj : j.val % 2 ≠ 0) :
    (law ho hp).E (fun x => turn u (val x i) * turn v (val x j)) = 0 := by
  simp only [law,val_odd _ i hi,val_even _ j hj]
  rw [Law.split _ _ (fun x : Block p true => turn (u == orient i) (x.z (slot i)))
    (fun y : Block p false => turn v (y.z (slot j))),
    block_mean ho hp true _ _ (by simp),if_pos rfl,zero_mul]

theorem phase_cross (ho : Odd p) (hp : 7 ≤ p) (i j : Mode p) (u v : Bool) (hne : i ≠ j) :
    (law ho hp).E (fun x => turn u (val x i) * turn v (val x j)) =
      if i.val % 2 = j.val % 2 then -(delta p:ℂ) else 0 := by
  by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
  · have he : i.val % 2 = j.val % 2 := by omega
    simp only [law, val_odd _ i hi, val_odd _ j hj,Law.pair,Law.const,if_pos he]
    exact block_cross ho hp true _ _ _ _ (slot_ne _ _ he hne)
  · rw [if_neg (by omega)]
    exact phase_mixed ho hp i j u v hi hj
  · rw [if_neg (by omega)]
    simp_rw [mul_comm (turn u _)]
    exact phase_mixed ho hp j i v u hj hi
  · have he : i.val % 2 = j.val % 2 := by omega
    simp only [law, val_even _ i hi, val_even _ j hj,Law.pair,Law.const,if_pos he]
    exact block_cross ho hp false _ _ _ _ (slot_ne _ _ he hne)

/-- Every draw annihilates every integral relation of the positive frequencies. -/
theorem compatible (hp : p.Prime) (h : 7 ≤ p) (x : Sample p) (c : Mode p → ℤ)
    (hc : (∑ i, (c i:ℝ) * freq p i) = 0) : ∏ i, phase x i ^ c i = 1 := by
  obtain ⟨r,hr⟩ := relations hp h c hc
  apply Circle.coe_injective
  change Circle.coeHom (∏ i, phase x i ^ c i) = 1
  rw [map_prod]
  let S := Finset.univ.filter (fun i : Mode p => i.val % 2 = 0)
  have hout (i : Mode p) (_ : i ∈ Finset.univ) (hi : i ∉ S) :
      Circle.coeHom (phase x i ^ c i) = 1 := by
    simp only [S, Finset.mem_filter,Finset.mem_univ,true_and] at hi
    rw [hr i,if_neg hi,zpow_zero,map_one]
  rw [← Finset.prod_subset (Finset.filter_subset _ _) hout]
  calc
    _ = ∏ i : Fin p, (x.1.z i)^r := by
      refine Finset.prod_bij (fun i _ => slot i) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro i hi j hj he
        have hi' := (Finset.mem_filter.mp hi).2
        have hj' := (Finset.mem_filter.mp hj).2
        exact Classical.byContradiction fun hne => slot_ne i j (hi'.trans hj'.symm) hne he
      · intro j _
        let i : Mode p := ⟨2*j.val, by have := j.isLt; omega⟩
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [i]⟩, ?_⟩
        apply Fin.ext
        simp [slot, i]
      · intro i hi
        have hi' := (Finset.mem_filter.mp hi).2
        rw [hr i, if_pos hi']
        change ((phase x i ^ _ : Circle) : ℂ) = _
        rw [Circle.coe_zpow]
        change val x i ^ _ = _
        rw [val, if_pos hi']
        by_cases hh : plus (i.val+1)
        · simp [orient,turn,hh]
        · simp only [orient,decide_eq_false hh, turn, Bool.false_eq_true, if_false, if_neg hh,
            ← Complex.inv_eq_conj (x.1.norm (slot i)), Complex.star_def]
          simp
    _ = 1 := by rw [Finset.prod_zpow, x.1.prod rfl, one_zpow]

end A60.FourPrime
end
