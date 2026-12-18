import A60.Certificate
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex

open A60.PathWalk

/-! For even modulus, sending the primitive (2q)-th root to its negative
    separates the two parity classes. We implement this inside Z[X]. -/
noncomputable section
namespace A60

open Polynomial

def zeta (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / ↑(2*(N+1) : ℕ))

theorem primitive_zeta (N : ℕ) : IsPrimitiveRoot (zeta N) (2*(N+1)) :=
  Complex.isPrimitiveRoot_exp _ (by omega)

theorem primitive_neg_zeta {N : ℕ} (hN : N % 2 = 1) :
    IsPrimitiveRoot (-zeta N) (2*(N+1)) := by
  have hc : (N+1+1).Coprime (2*(N+1)) :=
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).mul_right
      (Nat.coprime_self_add_left.mpr (by simp))
  have hp : zeta N ^ (N+1) = -1 := by
    unfold zeta
    rw [← Complex.exp_nat_mul]
    convert Complex.exp_pi_mul_I using 2
    push_cast
    have h : (N : ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : N+1 ≠ 0)
    field_simp
  simpa only [pow_succ (zeta N) (N+1), hp, neg_one_mul] using
    (primitive_zeta N).pow_of_coprime _ hc

theorem eval_neg_of_zero {N : ℕ} (hN : N % 2 = 1) {P : ℤ[X]}
    (h : aeval (zeta N) P = 0) : aeval (-zeta N) P = 0 := by
  have hd : minpoly ℤ (zeta N) ∣ P :=
    minpoly.isIntegrallyClosed_dvd ((primitive_zeta N).isIntegral (by omega)) h
  rw [← cyclotomic_eq_minpoly (primitive_zeta N) (by omega),
      cyclotomic_eq_minpoly (primitive_neg_zeta hN) (by omega)] at hd
  obtain ⟨Q, rfl⟩ := hd
  rw [map_mul, minpoly.aeval, zero_mul]

def modePacket {N : ℕ} (i : Fin N) : ℤ[X] :=
  X^(i.val+1) - X^(N+1-(i.val+1))

theorem packet_value {N : ℕ} (i : Fin N) :
    aeval (zeta N) (modePacket i) = (eigenvalue i : ℂ) := by
  let θ := ((i.val : ℝ)+1)*Real.pi/((N:ℝ)+1)
  have h : (N : ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : N+1 ≠ 0)
  have a : zeta N ^ (i.val+1) = Complex.exp ((θ:ℂ) * Complex.I) := by
    unfold zeta
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast [θ]
    field_simp
  have b : zeta N ^ (N+1-(i.val+1)) = -Complex.exp (-(θ:ℂ) * Complex.I) := by
    unfold zeta
    rw [← Complex.exp_nat_mul]
    have he : (↑(N+1-(i.val+1) : ℕ):ℂ) * (2 * Real.pi * Complex.I / ↑(2*(N+1) : ℕ)) =
        Real.pi * Complex.I + -(θ:ℂ) * Complex.I := by
      push_cast [Nat.cast_sub (show i.val+1 ≤ N+1 by omega), θ]
      simp only [Nat.cast_sub (Nat.le_of_lt i.isLt)]
      field_simp
      ring
    rw [he, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
  simp only [modePacket, map_sub, map_pow, aeval_X, a, b, sub_neg_eq_add, ← Complex.two_cos]
  simp [eigenvalue, θ, Complex.ofReal_cos]

/-- Zero-based parity. Even indices have odd labels and get the minus sign. -/
def band (N p : ℕ) : AddSubgroup ℝ where
  carrier := {x | ∃ P : ℤ[X], aeval (zeta N) P = (x : ℂ) ∧
    aeval (-zeta N) P = (if p = 0 then -1 else 1) * (x : ℂ)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨P, hx, hx'⟩ ⟨Q, hy, hy'⟩
    exact ⟨P+Q, by simp [hx, hy, hx', hy', mul_add]⟩
  neg_mem' := by
    rintro x ⟨P, hx, hx'⟩
    exact ⟨-P, by simp [hx, hx']⟩

theorem eigenvalue_mem_band {N : ℕ} (hN : N % 2 = 1) (i : Fin N) :
    eigenvalue i ∈ band N (i.val % 2) := by
  refine ⟨modePacket i, packet_value i, ?_⟩
  rw [← packet_value]
  simp only [modePacket, map_sub, map_pow, aeval_X]
  split_ifs with hp
  · rw [(Nat.odd_iff.mpr (show (i.val+1)%2 = 1 by omega)).neg_pow,
        (Nat.odd_iff.mpr (show (N+1-(i.val+1))%2 = 1 by omega)).neg_pow]
    ring
  · rw [(Nat.even_iff.mpr (show (i.val+1)%2 = 0 by omega)).neg_pow,
        (Nat.even_iff.mpr (show (N+1-(i.val+1))%2 = 0 by omega)).neg_pow, one_mul]

theorem disjoint_bands {N : ℕ} (hN : N % 2 = 1) :
    Disjoint (band N 0) (band N 1) := by
  rw [AddSubgroup.disjoint_def]
  rintro x ⟨P,hp,hp'⟩ ⟨Q,hq,hq'⟩
  have he := eval_neg_of_zero hN (P := P-Q) (by rw [map_sub,hp,hq,sub_self])
  simp only [map_sub, hp', hq', if_true, if_false, one_ne_zero, neg_one_mul, one_mul] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero]
  linear_combination -he/2

theorem band_disjoint_center {N : ℕ} (hN : N % 2 = 1) :
    Disjoint (band N (1 - N/2%2)) (band N (N/2%2)) := by
  rcases (show N/2%2 = 0 ∨ N/2%2 = 1 by omega) with h | h
  · rw [h]
    exact (disjoint_bands hN).symm
  · rw [h]
    exact disjoint_bands hN

theorem packet_test {N : ℕ} (P : ℤ[X]) :
    P %ₘ cyclotomic (2*(N+1)) ℤ = 0 ↔ aeval (zeta N) P = 0 := by
  rw [modByMonic_eq_zero_iff_dvd (cyclotomic.monic _ _),
      cyclotomic_eq_minpoly (primitive_zeta N) (by omega)]
  constructor
  · rintro ⟨Q,rfl⟩
    rw [map_mul, minpoly.aeval, zero_mul]
  · exact minpoly.isIntegrallyClosed_dvd ((primitive_zeta N).isIntegral (by omega))

theorem relation_test {N : ℕ} (c : Fin N → ℤ) :
    (∑ i, c i • modePacket i) %ₘ cyclotomic (2*(N+1)) ℤ = 0 ↔
      (∑ i, (c i : ℝ) * eigenvalue i) = 0 := by
  rw [packet_test, ← Complex.ofReal_eq_zero]
  simp [packet_value, zsmul_eq_mul]

end A60
