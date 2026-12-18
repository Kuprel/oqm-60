import A60.Bands

open A60.PathWalk A60.CosineQuadrature

/-!
Exact rational Fourier coefficients for polynomial seeds. A frequency is
encoded by an integer polynomial evaluated at the primitive (2q)-th root.
Coefficients are computed by shifts and the cyclotomic remainder test.
-/
noncomputable section
namespace A60

open Polynomial Real
variable {N : ℕ} {S : AddSubgroup ℝ} {ι : Type*}

structure Tone (N : ℕ) (S : AddSubgroup ℝ) where
  packet : ℤ[X]
  freq : ℝ
  mem : freq ∈ S
  sound : aeval (zeta N) packet = (freq : ℂ)

namespace Tone
def zero (N : ℕ) (S : AddSubgroup ℝ) : Tone N S :=
  ⟨0, 0, S.zero_mem, by simp⟩

def mode (i : Fin N) (hi : eigenvalue i ∈ S) : Tone N S :=
  ⟨modePacket i, eigenvalue i, hi, packet_value i⟩

def add (a b : Tone N S) : Tone N S :=
  ⟨a.packet + b.packet, a.freq + b.freq, S.add_mem a.mem b.mem,
   by rw [map_add,a.sound,b.sound,Complex.ofReal_add]⟩

def sub (a b : Tone N S) : Tone N S :=
  ⟨a.packet - b.packet, a.freq - b.freq, S.sub_mem a.mem b.mem,
   by rw [map_sub,a.sound,b.sound,Complex.ofReal_sub]⟩

def vanishes (a : Tone N S) : Prop :=
  a.packet %ₘ cyclotomic (2*(N+1)) ℤ = 0

theorem vanishes_iff (a : Tone N S) : a.vanishes ↔ a.freq = 0 := by
  rw [vanishes, packet_test, a.sound, Complex.ofReal_eq_zero]
end Tone

structure Recipe (N : ℕ) (S : AddSubgroup ℝ) where
  eval : ℝ → ℝ
  coeff : ℤ[X] → ℚ
  poly : CosPoly S eval
  ct : ∀ a : Tone N S,
    HasCT (fun t => eval t * cos (a.freq*t)) (coeff a.packet : ℝ)

namespace Recipe
def one (N : ℕ) (S : AddSubgroup ℝ) : Recipe N S where
  eval _ := 1
  coeff P := if P %ₘ cyclotomic (2*(N+1)) ℤ = 0 then 1 else 0
  poly := CosPoly.const S _
  ct := by
    intro a
    simp only [one_mul, packet_test, a.sound, Complex.ofReal_eq_zero]
    split_ifs with h
    · simpa [h] using HasCT.cosine a.freq
    · simpa [h] using HasCT.cosine a.freq

def scale (c : ℚ) (r : Recipe N S) : Recipe N S where
  eval t := c * r.eval t
  coeff P := c * r.coeff P
  poly := r.poly.scale _
  ct := by
    intro a
    simpa [mul_assoc] using (r.ct a).scale (c : ℝ)

def add (r s : Recipe N S) : Recipe N S where
  eval t := r.eval t + s.eval t
  coeff P := r.coeff P + s.coeff P
  poly := r.poly.add s.poly
  ct := by
    intro a
    simpa [add_mul] using (r.ct a).add (s.ct a)

def shift (r : Recipe N S) (w : Tone N S) : Recipe N S where
  eval t := r.eval t * cos (w.freq*t)
  coeff P := (r.coeff (w.packet+P) + r.coeff (w.packet-P))/2
  poly := r.poly.mul (CosPoly.wave w.mem)
  ct := by
    intro a
    have h := ((r.ct (w.add a)).add (r.ct (w.sub a))).scale (1/2)
    simp only [Tone.add, Tone.sub] at h
    convert h using 1
    · funext t
      rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]
      ring
    · push_cast
      ring

def sum (N : ℕ) (S : AddSubgroup ℝ) [Fintype ι] (r : ι → Recipe N S) : Recipe N S where
  eval t := ∑ i, (r i).eval t
  coeff P := ∑ i, (r i).coeff P
  poly := CosPoly.sum Finset.univ _ fun i _ => (r i).poly
  ct := by
    intro a
    have h := HasCT.sum Finset.univ (fun i t => (r i).eval t * cos (a.freq*t))
      (fun i => ((r i).coeff a.packet : ℝ)) fun i _ => (r i).ct a
    simpa [Finset.sum_mul] using h

theorem mass (r : Recipe N S) : HasCT r.eval (r.coeff 0 : ℝ) := by
  simpa [Tone.zero] using r.ct (Tone.zero N S)

end Recipe
end A60

end

/-! Build the two nonnegative degree-eight seeds and optional squares. -/
noncomputable section
namespace A60
open Real
variable {N : ℕ} {S : AddSubgroup ℝ} {ι : Type*}

structure Multiplier (N : ℕ) (S : AddSubgroup ℝ) where
  applyTo : Recipe N S → Recipe N S
  value : ℝ → ℝ
  spec : ∀ r t, (applyTo r).eval t = value t * r.eval t

namespace Multiplier
def constant (N : ℕ) (S : AddSubgroup ℝ) (d : ℚ) : Multiplier N S :=
  ⟨Recipe.scale d, fun _ => d, fun _ _ => rfl⟩

def wave (w : Tone N S) : Multiplier N S :=
  ⟨fun r => r.shift w, fun t => cos (w.freq*t), fun _ _ => mul_comm _ _⟩

def add (a b : Multiplier N S) : Multiplier N S where
  applyTo r := (a.applyTo r).add (b.applyTo r)
  value t := a.value t + b.value t
  spec r t := by simp [Recipe.add, a.spec, b.spec, add_mul]

def scale (d : ℚ) (a : Multiplier N S) : Multiplier N S where
  applyTo r := (a.applyTo r).scale d
  value t := d * a.value t
  spec r t := by simp [Recipe.scale, a.spec, mul_assoc]

def mul (a b : Multiplier N S) : Multiplier N S where
  applyTo r := a.applyTo (b.applyTo r)
  value t := a.value t * b.value t
  spec r t := by rw [a.spec, b.spec, mul_assoc]

def sq (a : Multiplier N S) := a.mul a

def sum [Fintype ι] (a : ι → Multiplier N S) : Multiplier N S where
  applyTo r := Recipe.sum N S (fun i => (a i).applyTo r)
  value t := ∑ i, (a i).value t
  spec r t := by simp [Recipe.sum, spec, Finset.sum_mul]

def asRecipe (a : Multiplier N S) := a.applyTo (Recipe.one N S)

theorem eval_asRecipe (a : Multiplier N S) (t : ℝ) :
    a.asRecipe.eval t = a.value t := by
  rw [asRecipe, a.spec]
  simp [Recipe.one]

theorem sq_nonneg (a : Multiplier N S) (t : ℝ) : 0 ≤ a.sq.value t :=
  mul_self_nonneg _

def quarticSquare (y : Multiplier N S) (a b : ℚ) : Multiplier N S :=
  ((y.sq.add (y.scale a)).add (constant N S b)).sq

def normSq [Fintype ι] (w : ι → Tone N S) : Multiplier N S :=
  sum fun i => sum fun j => wave ((w i).sub (w j))

theorem normSq_value [Fintype ι] (w : ι → Tone N S) (t : ℝ) :
    (normSq w).value t = (∑ i, cos ((w i).freq*t))^2 + (∑ i, sin ((w i).freq*t))^2 := by
  simp only [normSq, sum, wave, Tone.sub, sub_mul, Real.cos_sub, pow_two,
    Finset.sum_mul_sum, Finset.sum_add_distrib]

theorem normSq_nonneg [Fintype ι] (w : ι → Tone N S) (t : ℝ) :
    0 ≤ (normSq w).value t := by
  rw [normSq_value]
  positivity

def oddSeed [Fintype ι] (w : ι → Tone N S) : Multiplier N S :=
  let m : ℚ := Fintype.card ι
  quarticSquare (normSq w) (-9*m) (16*m^2)

theorem odd_nonneg [Fintype ι] (w : ι → Tone N S) (t : ℝ) :
    0 ≤ (oddSeed w).value t := sq_nonneg _ _

def evenSeed [Fintype ι] (w : ι → Tone N S) (s g A : ℚ) : Multiplier N S :=
  let n : ℚ := Fintype.card ι
  let y := (constant N S s).add ((sum fun i => wave (w i)).scale 2)
  let z := (constant N S g).add ((sum fun i => wave ((w i).add (w i))).scale (-2))
  (quarticSquare y.sq (-14*(2*n)) (40*(2*n)^2)).add (z.sq.scale (A/(2*g)))

theorem even_nonneg [Fintype ι] (w : ι → Tone N S) (s g A : ℚ) (hg : 0 < g) (ha : 0 ≤ A)
    (t : ℝ) : 0 ≤ (evenSeed w s g A).value t := by
  unfold evenSeed
  dsimp only [add, scale]
  exact add_nonneg (sq_nonneg _ _) (mul_nonneg (by positivity) (sq_nonneg _ _))

end Multiplier
end A60

end

noncomputable section
namespace A60
open Polynomial Real
variable {N : ℕ} {S : AddSubgroup ℝ} {ι : Type*} [Fintype ι]

/-- Oriented tests and their normalized rational targets. Every condition
    below is on rational numbers or integer polynomial remainders. -/
structure RationalChecks (w : ι → Tone N S) (u : ι → ℚ) (r : Recipe N S) (T : ℚ) :
    Prop where
  nonzero : ∀ i, ¬(w i).vanishes
  distinct : ∀ i j, ((w i).sub (w j)).vanishes → i = j
  noOpp : ∀ i j, ¬((w i).add (w j)).vanishes
  pos : 0 < T
  slack : r.coeff 0 + ∑ i, 2 * |r.coeff (w i).packet - T*u i| < T

def RationalChecks.toBlock {w : ι → Tone N S} {u : ι → ℚ} {r : Recipe N S} {T : ℚ}
    (hc : RationalChecks w u r T) (hr : ∀ t, 0 ≤ r.eval t) : Block ι S where
  freq i := (w i).freq
  goal i := (u i : ℝ)
  seed := r.eval
  mass := r.coeff 0
  total := T
  raw i := r.coeff (w i).packet
  mem i := (w i).mem
  distinct i j h := hc.distinct i j (((w i).sub (w j)).vanishes_iff.mpr (sub_eq_zero.mpr h))
  nonzero i h := hc.nonzero i ((w i).vanishes_iff.mpr h)
  noOpp i j h := hc.noOpp i j (((w i).add (w j)).vanishes_iff.mpr h)
  pos := by exact_mod_cast hc.pos
  nonneg := hr
  poly := r.poly
  constant := r.mass
  shifted i := r.ct (w i)
  slack := by exact_mod_cast hc.slack

/-- Two noninteracting frequency groups for every odd number of vertices. -/
theorem uniform_even_modulus {κ : Type*} [Fintype κ] (hN : N % 2 = 1)
    (b : Block ι (band N (1-N/2%2))) (c : Block κ (band N (N/2%2)))
    (hb : GroupTargets b (1-N/2%2) 0 N)
    (hc : GroupTargets c (N/2%2) (-(1/(N : ℝ))) N) : UniformLaw N :=
  even_q_of_representatives hN b c (band_disjoint_center hN) hb hc

end A60

end
