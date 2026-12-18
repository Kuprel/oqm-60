import A60.Tail
import A60.Short
import A60.Grid
import A60.Requests

open A60.PathWalk

/-!
Canonical finite arithmetic assertions for the existence direction of A60.
One equation per test is obtained by taking a rational Fourier coefficient,
using only additions and shifts of integer polynomials.
-/
noncomputable section
namespace A60.Checks

open Multiplier
variable {N : ℕ}

/-- Odd modulus. Even (one-based) mode labels. -/
def oddList (N : ℕ) (i : Fin (N/2)) : Tone N ⊤ :=
  Tone.mode ⟨2*i.val+1, by omega⟩ (by simp)

/-- The five actual three-lines at q = 33. The slots in the paper have
    one-based labels i, 11-i and 11+i for i in 1 through 5. -/
def triple33 (N : ℕ) (h : N = 32) (i : Fin 5) : Fin 3 → Tone N ⊤ :=
  ![oddList N ⟨i.val, by omega⟩, oddList N ⟨9-i.val, by omega⟩,
    oddList N ⟨11+i.val, by omega⟩]

def oddWeight (N : ℕ) : Multiplier N ⊤ :=
  if N/2 < 2 then constant N ⊤ 0
  else if h : N = 32 then
    (oddSeed (oddList N)).add
      ((Multiplier.sum (fun i => normSq (triple33 N h i))).scale 17072)
  else oddSeed (oddList N)

theorem oddWeight_pos (N : ℕ) (t : ℝ) : 0 ≤ (oddWeight N).asRecipe.eval t := by
  rw [eval_asRecipe]
  unfold oddWeight
  split_ifs with hm he
  · simp [constant]
  · refine add_nonneg (odd_nonneg _ t) ?_
    dsimp only [scale, Multiplier.sum]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => normSq_nonneg _ t)
  · exact odd_nonneg _ t

def goal (N : ℕ) : ℚ := -(1/(N : ℚ))

def Odd (N : ℕ) : Prop :=
  ∃ T : ℚ, RationalChecks (request (oddList N) : Test (N/2) 0 → _)
    (requested (goal N) 0 0) (oddWeight N).asRecipe T

theorem odd_suffices (hN : N%2 = 0) (h : Odd N) : UniformLaw N := by
  obtain ⟨T,hT⟩ := h
  let b := hT.toBlock (oddWeight_pos N)
  have htab := request_table hT (oddWeight_pos N)
  have rep (i : Fin N) (hi : i.val%2 = 1) :
      ∃ j, (oddList N j).freq = eigenvalue i := by
    refine ⟨⟨i.val/2,by omega⟩, ?_⟩
    unfold oddList Tone.mode
    dsimp only
    congr 1
    ext
    dsimp
    omega
  apply odd_q_of_representatives hN b
  · intro i j hi hj hij
    let a : Fin (N/2) := ⟨i.val/2,by omega⟩
    let c : Fin (N/2) := ⟨j.val/2,by omega⟩
    have eqi : (oddList N a).freq = eigenvalue i := by
      simp only [a, oddList, Tone.mode]
      congr 1
      ext
      dsimp
      omega
    have eqj : (oddList N c).freq = eigenvalue j := by
      simp only [c, oddList, Tone.mode]
      congr 1
      ext
      dsimp
      omega
    have hne : a ≠ c := by
      intro he
      have he' : i.val/2 = j.val/2 := congrArg Fin.val he
      omega
    rw [← eqi, ← eqj]
    simpa only [b, goal, Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
      using htab.diff a c hne
  · intro i j hi hj
    obtain ⟨a,ha⟩ := rep i hi
    obtain ⟨c,hc⟩ := rep j hj
    rw [← ha, ← hc]
    simpa only [Rat.cast_zero] using htab.plus a c

/-- Even modulus. Split the positive half of the spectrum by zero-based
    parity p. The rank within that class is the zero-based index divided by two. -/
def count (N p : ℕ) := (N/2 + 1 - p)/2

def evenList (N p : ℕ) (hN : N%2 = 1) (hp : p ≤ 1) (i : Fin (count N p)) :
    Tone N (band N p) :=
  let r : Fin N := ⟨2*i.val+p, by have h := i.isLt; unfold count at h; omega⟩
  Tone.mode r (by
    have hr : r.val%2 = p := by dsimp [r]; omega
    simpa only [hr] using eigenvalue_mem_band hN r)

def evenWeight (N p : ℕ) (hN : N%2 = 1) (hp : p ≤ 1) (s g A : ℚ) :
    Multiplier N (band N p) :=
  if count N p < 2 then constant N (band N p) 0
  else evenSeed (evenList N p hN hp) s g A

theorem evenWeight_pos (N p : ℕ) (hN : N%2 = 1) (hp : p ≤ 1) (s g A : ℚ)
    (hg : 0 < g) (ha : 0 ≤ A) (t : ℝ) :
    0 ≤ (evenWeight N p hN hp s g A).asRecipe.eval t := by
  rw [eval_asRecipe]
  unfold evenWeight
  split
  · simp [constant]
  · exact even_nonneg _ _ _ _ hg ha t

def Group (N p : ℕ) (hN : N%2 = 1) (hp : p ≤ 1) (s : ℚ) : Prop :=
  ∃ g A T : ℚ, 0 < g ∧ 0 ≤ A ∧
    RationalChecks (request (evenList N p hN hp) : Test (count N p) 1 → _)
      (requested (goal N) (goal N) (s * goal N)) (evenWeight N p hN hp s g A).asRecipe T

theorem group_suffices {p : ℕ} {hN : N%2 = 1} {hp : p ≤ 1} {s : ℚ} (h : Group N p hN hp s) :
    ∃ b : Block (Test (count N p) 1) (band N p), GroupTargets b p ((s : ℝ)*(-(1/(N:ℝ)))) N := by
  obtain ⟨g,A,T,hg,hA,hT⟩ := h
  have hpos := evenWeight_pos N p hN hp s g A hg hA
  have htab := request_table hT hpos
  let idx := fun (i : Fin N) (hi : i.val%2 = p) (hleft : 2*i.val+1<N) =>
    (⟨i.val/2, by unfold count; omega⟩ : Fin (count N p))
  have eq (i : Fin N) (hi : i.val%2 = p) (hleft : 2*i.val+1<N) :
      (evenList N p hN hp (idx i hi hleft)).freq = eigenvalue i := by
    simp only [evenList, Tone.mode, idx]
    congr 1
    ext
    dsimp
    omega
  refine ⟨hT.toBlock hpos, ?_, ?_, ?_⟩
  · intro i hi hl
    rw [← eq i hi hl]
    simpa only [goal, Rat.cast_mul, Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
      using htab.single (by decide) (idx i hi hl)
  · intro i j hi hj hl hr hne
    have hne' : idx i hi hl ≠ idx j hj hr := by
      intro he
      have he' : i.val/2 = j.val/2 := congrArg Fin.val he
      omega
    rw [← eq i hi hl, ← eq j hj hr]
    simpa only [goal, Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
      using htab.diff _ _ hne'
  · intro i j hi hj hl hr
    rw [← eq i hi hl, ← eq j hj hr]
    simpa only [goal, Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
      using htab.plus (idx i hi hl) (idx j hj hr)

def Even (N : ℕ) (hN : N%2 = 1) : Prop :=
  Group N (1-N/2%2) hN (by omega) 0 ∧ Group N (N/2%2) hN (by omega) 1

theorem even_suffices (hN : N%2 = 1) (h : Even N hN) : UniformLaw N := by
  obtain ⟨b,hb⟩ := group_suffices h.1
  obtain ⟨c,hc⟩ := group_suffices h.2
  rw [Rat.cast_zero, zero_mul] at hb
  rw [Rat.cast_one, one_mul] at hc
  exact uniform_even_modulus hN b c hb hc

def Valid (N : ℕ) : Prop := if h : N%2 = 1 then Even N h else Odd N

/-- This is a conditional reduction. The unproved part of existence is
    to establish Valid N for every admissible path size. -/
theorem uniform_of_valid (h : Valid N) : UniformLaw N := by
  unfold Valid at h
  split at h
  · exact even_suffices _ h
  · exact odd_suffices (by omega) h

end A60.Checks

namespace A60

/-- Exactly the moduli in the existence direction of the classification. -/
def Admissible (q : ℕ) : Prop :=
  3 ≤ q ∧ ¬(6 ∣ q ∧ 12 ≤ q) ∧ ¬15 ∣ q ∧ ¬21 ∣ q

/-- Outstanding arithmetic assertion. This declaration is a proposition,
    not an assumed axiom or an unconditional theorem. -/
def ArithmeticGoal : Prop :=
  ∀ N : ℕ, Admissible (N+1) → Checks.Valid N

theorem uniform_of_arithmetic (arith : ArithmeticGoal) {N : ℕ}
    (h : Admissible (N+1)) : UniformLaw N :=
  Checks.uniform_of_valid (arith N h)

end A60
