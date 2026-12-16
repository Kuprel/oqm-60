import A60.Support

/-! Exact coefficients on the integer lattice, before collecting the short
    relations. Every rule acts on the same Recipe used by Checks.Valid. -/

noncomputable section
namespace A60.Words
open Finset Multiplier
abbrev V (ι : Type) := ι → ℤ
abbrev F (ι : Type) := V ι → ℚ

variable {ι : Type} [Fintype ι]
variable {N : ℕ} {S : AddSubgroup ℝ}

def unit [DecidableEq ι] (i : ι) : V ι := fun j => if j = i then 1 else 0
def weight (v : V ι) : ℕ := ∑ i, (v i).natAbs
def charge (v : V ι) : ℤ := ∑ i, v i

@[simp] theorem weight_zero : weight (0 : V ι) = 0 := by simp [weight]
@[simp] theorem weight_unit [DecidableEq ι] (i : ι) : weight (unit i) = 1 := by
  simp [weight, unit, apply_ite Int.natAbs]
@[simp] theorem weight_neg (v : V ι) : weight (-v) = weight v := by
  simp [weight]
theorem weight_add (v u : V ι) : weight (v+u) ≤ weight v + weight u := by
  unfold weight
  rw [← sum_add_distrib]
  exact sum_le_sum (fun i _ => Int.natAbs_add_le _ _)
theorem weight_sub (v u : V ι) : weight (v-u) ≤ weight v + weight u := by
  simpa [sub_eq_add_neg] using weight_add v (-u)

@[simp] theorem charge_zero : charge (0 : V ι) = 0 := by simp [charge]
@[simp] theorem charge_unit [DecidableEq ι] (i : ι) : charge (unit i) = 1 := by simp [charge,unit]
@[simp] theorem charge_neg (v : V ι) : charge (-v) = -charge v := by simp [charge]
@[simp] theorem charge_add (v u : V ι) : charge (v+u) = charge v + charge u := by
  simp [charge,sum_add_distrib]
@[simp] theorem charge_sub (v u : V ι) : charge (v-u) = charge v - charge u := by
  simp [charge,sum_sub_distrib]

variable (w : ι → Tone N S)
def freq (v : V ι) : ℝ := ∑ i, (v i : ℝ) * (w i).freq
@[simp] theorem freq_zero : freq w 0 = 0 := by simp [freq]
@[simp] theorem freq_unit [DecidableEq ι] (i : ι) : freq w (unit i) = (w i).freq := by
  simp [freq, unit, ite_mul]
@[simp] theorem freq_neg (v : V ι) : freq w (-v) = -freq w v := by simp [freq]
@[simp] theorem freq_add (v u : V ι) : freq w (v+u) = freq w v + freq w u := by
  simp [freq, add_mul, sum_add_distrib]
@[simp] theorem freq_sub (v u : V ι) : freq w (v-u) = freq w v - freq w u := by
  simp [freq, sub_mul, sum_sub_distrib]

def kernel : F ι := fun v => if freq w v = 0 then 1 else 0
def Reads (r : Recipe N S) (f : F ι) : Prop :=
  ∀ (a : Tone N S) (v : V ι), a.freq = freq w v ∨ a.freq = -freq w v → r.coeff a.packet = f v

theorem reads_one : Reads w (Recipe.one N S) (kernel w) := by
  intro a v h
  have ha := a.sound
  simp only [Recipe.one, packet_test, ha, Complex.ofReal_eq_zero, kernel]
  rcases h with h|h <;> simp [h]

variable {w} {r r' : Recipe N S} {f g : F ι}

theorem Reads.zero (h : Reads w r f) : r.coeff 0 = f 0 :=
  h (Tone.zero N S) 0 (Or.inl (by simp [Tone.zero]))

theorem Reads.scale (h : Reads w r f) (c : ℚ) : Reads w (r.scale c) (c • f) := by
  intro a v ha
  simp only [Recipe.scale, Pi.smul_apply, smul_eq_mul, h a v ha]

theorem Reads.add (h : Reads w r f) (h' : Reads w r' g) :
    Reads w (r.add r') (f+g) := by
  intro a v ha
  simp only [Recipe.add, Pi.add_apply, h a v ha,h' a v ha]

theorem reads_sum {κ : Type} [Fintype κ] {r : κ → Recipe N S} {f : κ → F ι}
    (h : ∀ i, Reads w (r i) (f i)) : Reads w (Recipe.sum N S r) (∑ i, f i) := by
  intro a v ha
  simp only [Recipe.sum, Finset.sum_apply]
  exact sum_congr rfl fun i _ => h i a v ha

def average (u : V ι) (f : F ι) : F ι := fun v => (f (v+u) + f (v-u))/2

theorem Reads.shift (h : Reads w r f) (b : Tone N S) (u : V ι) (hb : b.freq = freq w u) :
    Reads w (r.shift b) (average u f) := by
  intro a v ha
  change (r.coeff (b.add a).packet + r.coeff (b.sub a).packet)/2 = _
  rcases ha with ha|ha
  · rw [h _ (v+u) (Or.inl (by simp [Tone.add, hb, ha, add_comm])),
      h _ (v-u) (Or.inr (by simp [Tone.sub,hb,ha]))]
    rfl
  · rw [h _ (v-u) (Or.inr (by simp [Tone.add,hb,ha]; ring)),
      h _ (v+u) (Or.inl (by simp [Tone.sub,hb,ha,add_comm])), add_comm]
    rfl

end A60.Words
end

noncomputable section
namespace A60.Words
open Finset Multiplier
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {N : ℕ} {S : AddSubgroup ℝ}
variable {w : ι → Tone N S} {r : Recipe N S} {f : F ι}

abbrev Op (ι : Type) := Module.End ℚ (F ι)

def up : Op ι where
  toFun f v := ∑ i, f (v+unit i)
  map_add' := by intro f g; ext v; simp only [Pi.add_apply, sum_add_distrib]
  map_smul' := by intro c f; ext v; simp [mul_sum]

def down : Op ι where
  toFun f v := ∑ i, f (v-unit i)
  map_add' := by intro f g; ext v; simp only [Pi.add_apply, sum_add_distrib]
  map_smul' := by intro c f; ext v; simp [mul_sum]

theorem up_apply (f : F ι) (v : V ι) : up f v = ∑ i, f (v+unit i) := rfl
theorem down_apply (f : F ι) (v : V ι) : down f v = ∑ i, f (v-unit i) := rfl

def pairs : Op ι := up * down
def step (s : ℚ) : Op ι := s • (1 : Op ι) + (up + down)

theorem pairs_apply (f : F ι) (v : V ι) :
    pairs f v = ∑ i, ∑ j, f (v+unit i-unit j) := rfl

theorem step_apply (s : ℚ) (f : F ι) (v : V ι) :
    step s f v = s*f v + ∑ i, (f (v+unit i) + f (v-unit i)) := by
  rw [sum_add_distrib]
  rfl

theorem comm : Commute (up : Op ι) down := by
  change up * down = (down : Op ι) * up
  ext f v
  change (∑ i, ∑ j, f (v+unit i-unit j)) = ∑ j, ∑ i, f (v-unit j+unit i)
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by congr 1; abel

theorem Reads.normSq (h : Reads w r f) :
    Reads w ((Multiplier.normSq w).applyTo r) (pairs f) := by
  have hs (i j : ι) := h.shift ((w i).sub (w j)) (unit i - unit j)
    (by simp [Tone.sub])
  have hr := reads_sum (fun i => reads_sum (hs i))
  have he : (∑ i, ∑ j, average (unit i - unit j) f) = pairs f := by
    ext v
    simp only [Finset.sum_apply, average, ← Finset.sum_div, sum_add_distrib, pairs_apply,
      ← add_sub_assoc, sub_sub_eq_add_sub]
    have he' : (∑ i, ∑ j, f (v + unit j - unit i)) = ∑ i, ∑ j, f (v + unit i - unit j) :=
      sum_comm
    rw [he']
    ring
  rw [he] at hr
  exact hr

def walkFactor (w : ι → Tone N S) (s : ℚ) : Multiplier N S :=
  (constant N S s).add ((Multiplier.sum fun i => wave (w i)).scale 2)

theorem Reads.walkFactor (h : Reads w r f) (s : ℚ) :
    Reads w ((Words.walkFactor w s).applyTo r) (step s f) := by
  have hs (i : ι) := h.shift (w i) (unit i) (by simp)
  have hr := (h.scale s).add ((reads_sum hs).scale 2)
  have he : s • f + (2:ℚ) • (∑ i, average (unit i) f) = step s f := by
    ext v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, average,
      ← Finset.sum_div, step_apply]
    ring
  rw [he] at hr
  exact hr

end A60.Words
end

noncomputable section
namespace A60.Words
open Finset Multiplier
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {N : ℕ} {S : AddSubgroup ℝ}
variable {w : ι → Tone N S} {r : Recipe N S} {f : F ι}

def square (T : Op ι) (a b : ℚ) : Op ι :=
  T^4 + (2*a) • T^3 + (a^2+2*b) • T^2 + (2*a*b) • T + b^2 • (1 : Op ι)

omit [Fintype ι] [DecidableEq ι] in
theorem square_apply (T : Op ι) (a b : ℚ) (f : F ι) (v : V ι) :
    square T a b f v = (T^4) f v + (2*a) * (T^3) f v +
      (a^2+2*b) * (T^2) f v + (2*a*b)*T f v + b^2*f v := rfl

omit [DecidableEq ι] in
theorem Reads.quartic (h : Reads w r f) {y : Multiplier N S} {T : Op ι}
    (hy : ∀ {r f}, Reads w r f → Reads w (y.applyTo r) (T f)) (a b : ℚ) :
    Reads w ((quarticSquare y a b).applyTo r) (square T a b f) := by
  let P (f : F ι) := T (T f) + a • T f + b • f
  let H (r : Recipe N S) := ((y.sq.add (y.scale a)).add (constant N S b)).applyTo r
  have hz {r f} (hr : Reads w r f) : Reads w (H r) (P f) :=
    ((hy (hy hr)).add ((hy hr).scale a)).add (hr.scale b)
  have he : P (P f) = square T a b f := by
    ext v
    rw [square_apply]
    simp only [P, map_add, map_smul, pow_succ, pow_zero, Module.End.one_apply,
      Module.End.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [← he]
  exact hz (hz h)

def oddOp : Op ι :=
  let m := (Fintype.card ι : ℚ)
  square pairs (-9*m) (16*m^2)

def evenOp (s : ℚ) : Op ι :=
  let n := (Fintype.card ι : ℚ)
  square ((step s)^2) (-14*(2*n)) (40*(2*n)^2)

theorem odd_read (w : ι → Tone N S) :
    Reads w (oddSeed w).asRecipe (oddOp (kernel w)) :=
  (reads_one w).quartic (y := Multiplier.normSq w) (T := pairs) (fun h => h.normSq) _ _

def doubles (g : ℚ) : Op ι where
  toFun f v := g*f v - ∑ i : ι, (f (v+(unit i+unit i)) + f (v-(unit i+unit i)))
  map_add' := by
    intro f f'
    ext v
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' := by
    intro c f
    ext v
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, ← mul_add, ← mul_sum]
    ring

theorem Reads.double (h : Reads w r f) (g : ℚ) :
    Reads w (((constant N S g).add
      ((Multiplier.sum fun i => wave ((w i).add (w i))).scale (-2))).applyTo r) (doubles g f) := by
  have hs (i : ι) := h.shift ((w i).add (w i)) (unit i + unit i) (by simp [Tone.add])
  have hr := (h.scale g).add ((reads_sum hs).scale (-2))
  have he : g • f + (-2:ℚ) • (∑ i, average (unit i + unit i) f) = doubles g f := by
    ext v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, average,
      ← Finset.sum_div, doubles, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  rw [he] at hr
  exact hr

theorem even_read (w : ι → Tone N S) (s g A : ℚ) :
    Reads w (evenSeed w s g A).asRecipe
      (evenOp s (kernel w) + (A/(2*g)) • (doubles g (doubles g (kernel w))) ) := by
  have h := reads_one w
  have hsq {r f} (h' : Reads w r f) :
      Reads w ((walkFactor w s).sq.applyTo r) (((step s)^2) f) := by
    rw [pow_two]
    exact (h'.walkFactor s).walkFactor s
  exact (h.quartic (y := (walkFactor w s).sq) (T := (step s)^2) hsq _ _).add
    (((h.double g).double g).scale _)

end A60.Words
end

noncomputable section
namespace A60.Words
open Finset
variable {ι : Type} [Fintype ι]

/-- An operator of radius d only sees offsets of weight at most d.
    If balanced is true, each offset must also have charge zero.
    The two centers allow translation to a single delta function. -/
def LocalOp (T : Op ι) (d : ℕ) (balanced : Bool) : Prop :=
  ∀ (f g : F ι) (v v' : V ι),
    (∀ z, weight z ≤ d → (balanced = true → charge z = 0) →
      f (v+z) = g (v'+z)) → T f v = T g v'

namespace LocalOp
variable {T U : Op ι} {d e : ℕ} {b : Bool}

theorem one : LocalOp (1 : Op ι) 0 b := by
  intro f g v v' h
  simpa using h 0 (by simp) (by simp)

theorem weaken (h : LocalOp T d b) (he : d ≤ e) : LocalOp T e b :=
  fun f g v v' h' => h f g v v' fun z hz => h' z (le_trans hz he)

theorem add (ht : LocalOp T d b) (hu : LocalOp U d b) : LocalOp (T+U) d b := by
  intro f g v v' h
  exact congrArg₂ (· + ·) (ht f g v v' h) (hu f g v v' h)

theorem scale (ht : LocalOp T d b) (a : ℚ) : LocalOp (a • T) d b := by
  intro f g v v' h
  exact congrArg (a * ·) (ht f g v v' h)

theorem mul (ht : LocalOp T d b) (hu : LocalOp U e b) : LocalOp (T*U) (d+e) b := by
  intro f g v v' h
  apply ht (U f) (U g)
  intro z hz hcz
  apply hu
  intro y hy hcy
  rw [add_assoc, add_assoc]
  apply h (z+y) ((weight_add _ _).trans (Nat.add_le_add hz hy))
  intro hb
  simp [hcz hb, hcy hb]

theorem pow (ht : LocalOp T d b) (k : ℕ) : LocalOp (T^k) (k*d) b := by
  induction k with
  | zero => simpa using (one (ι := ι) (b := b))
  | succ k ih => rw [pow_succ,Nat.succ_mul]; exact ih.mul ht

theorem square (ht : LocalOp T d b) (a c : ℚ) : LocalOp (Words.square T a c) (4*d) b := by
  unfold Words.square
  refine ((((ht.pow 4).add (((ht.pow 3).weaken ?_).scale _)).add
    (((ht.pow 2).weaken ?_).scale _)).add ((ht.weaken ?_).scale _)).add
    ((one.weaken (Nat.zero_le _)).scale _) <;> omega

end LocalOp
variable [DecidableEq ι]

theorem pairs_local : LocalOp (pairs : Op ι) 2 true := by
  intro f g v v' h
  rw [pairs_apply, pairs_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [add_sub_assoc,add_sub_assoc]
  exact h _ (by simpa using weight_sub (unit i) (unit j)) (by simp)

theorem step_local (s : ℚ) : LocalOp (step s : Op ι) 1 false := by
  intro f g v v' h
  have hv : f v = g v' := by simpa using h 0 (by simp) (by simp)
  rw [step_apply, step_apply, hv]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  rw [h (unit i) (by simp) (by simp), sub_eq_add_neg, sub_eq_add_neg,
    h (-unit i) (by simp) (by simp)]

theorem doubles_local (g : ℚ) : LocalOp (doubles g : Op ι) 2 false := by
  intro f f' v v' h
  have hv : f v = f' v' := by simpa using h 0 (by simp) (by simp)
  simp only [doubles, LinearMap.coe_mk, AddHom.coe_mk,hv]
  refine congrArg (_ - ·) (sum_congr rfl fun i _ => ?_)
  have hu : weight (unit i + unit i) ≤ 2 := by simpa using weight_add (unit i) (unit i)
  rw [h _ hu (by simp), sub_eq_add_neg, sub_eq_add_neg,
    h (-(unit i + unit i)) (by rw [weight_neg]; exact hu) (by simp)]

theorem odd_local : LocalOp (oddOp : Op ι) 8 true := pairs_local.square _ _
theorem even_local (s : ℚ) : LocalOp (evenOp s : Op ι) 8 false :=
  ((step_local s).pow 2).square _ _

end A60.Words
end

noncomputable section
namespace A60.Words
open Finset Multiplier

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {N : ℕ} {S : AddSubgroup ℝ}
variable {w : ι → Tone N S} {R : Finset (V ι)} {b : Bool}

def delta : F ι := fun v => if v = 0 then 1 else 0

def Accept (b : Bool) (x : ℤ) : Prop := b = true → x = 0 ∨ x = 2 ∨ x = -2

/-- The finite set includes zero. It suffices to test the indicated
    charges for the odd seed since it uses only paired steps. -/
def Covers (w : ι → Tone N S) (R : Finset (V ι)) (b : Bool) : Prop :=
  ∀ v, weight v ≤ 10 → Accept b (charge v) → (v ∈ R ↔ freq w v = 0)

omit [DecidableEq ι] in
theorem LocalOp.translate {T : Op ι} {k : ℕ} (ht : LocalOp T k b) (f : F ι) (v r : V ι) :
    T (fun z => f (z-r)) v = T f (v-r) := by
  apply ht
  intro z _ _
  rw [add_sub_right_comm]

omit [DecidableEq ι] in
theorem Covers.eval (hr : Covers w R b) {T : Op ι} {k : ℕ} (ht : LocalOp T k b)
    (hk : k ≤ 8) (v : V ι) (hv : weight v ≤ 2) (hc : Accept b (charge v)) :
    T (kernel w) v = ∑ r ∈ R, T delta (v-r) := by
  let f (r : V ι) : F ι := fun z => delta (z-r)
  have he : T (kernel w) v = T (∑ r ∈ R, f r) v := by
    apply ht
    intro z hz hcz
    have hw : weight (v+z) ≤ 10 := (weight_add _ _).trans (by omega)
    have hacc : Accept b (charge (v+z)) := by
      intro hb
      simpa [hcz hb] using hc hb
    have hm := hr _ hw hacc
    simp only [kernel, Finset.sum_apply, f, delta, sub_eq_zero]
    simp [hm]
  rw [he, map_sum, Finset.sum_apply]
  exact sum_congr rfl fun r _ => ht.translate delta v r

def correction (g A : ℚ) : Op ι := (A/(2*g)) • ((doubles g)^2)

theorem correction_local (g A : ℚ) : LocalOp (correction g A : Op ι) 4 false :=
  ((doubles_local g).pow 2).scale _

theorem Covers.odd (hr : Covers w R true) (a : Tone N S) (v : V ι)
    (ha : a.freq = freq w v) (hv : weight v ≤ 2) (hc : Accept true (charge v)) :
    (oddSeed w).asRecipe.coeff a.packet = ∑ r ∈ R, oddOp delta (v-r) :=
  ((odd_read w) a v (Or.inl ha)).trans (hr.eval odd_local (by decide) v hv hc)

theorem Covers.even (hr : Covers w R false) (s g A : ℚ) (a : Tone N S) (v : V ι)
    (ha : a.freq = freq w v) (hv : weight v ≤ 2) :
    (evenSeed w s g A).asRecipe.coeff a.packet =
      ∑ r ∈ R, (evenOp s + correction g A : Op ι) delta (v-r) := by
  have ht := (even_local (ι := ι) s).add
    ((correction_local g A).weaken (show 4 ≤ 8 by decide))
  rw [even_read w s g A a v (Or.inl ha), ← hr.eval ht (by decide) v hv (by simp [Accept])]
  rw [correction,pow_two]
  rfl

end A60.Words
end

noncomputable section
namespace A60.Words
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem down_zero (n : ℕ) (v : V ι) (h : charge v ≠ (n:ℤ)) :
    (down^n : Op ι) delta v = 0 := by
  induction n generalizing v with
  | zero =>
    have hv : v ≠ 0 := by rintro rfl; simp at h
    simp [delta,hv]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, down_apply]
    exact sum_eq_zero fun i _ => ih _ (by simp; omega)

theorem mixed_zero (k n : ℕ) (v : V ι) (h : charge v + (k:ℤ) ≠ (n:ℤ)) :
    (up^k * down^n : Op ι) delta v = 0 := by
  induction k generalizing v with
  | zero => rw [pow_zero, one_mul]; exact down_zero n v (by simpa using h)
  | succ k ih =>
    rw [pow_succ', mul_assoc, Module.End.mul_apply, up_apply]
    exact sum_eq_zero fun i _ => ih _ (by simp; omega)

theorem pairs_zero (k : ℕ) (v : V ι) (h : charge v ≠ 0) :
    (pairs^k : Op ι) delta v = 0 := by
  rw [pairs, comm.mul_pow]
  exact mixed_zero _ _ _ (by omega)

theorem balanced (k : ℕ) (v : V ι) (h : charge v = 0) :
    ((step 0)^(2*k) : Op ι) delta v =
      ((2*k).choose k : ℚ) * (pairs^k : Op ι) delta v := by
  rw [step, zero_smul,zero_add,comm.add_pow, LinearMap.sum_apply,Finset.sum_apply]
  have he (i : ℕ) : ((up^i * down^(2*k-i) * ((2*k).choose i : Op ι)) : Op ι) delta v =
      ((2*k).choose i : ℚ) * (up^i * down^(2*k-i) : Op ι) delta v := by
    rw [Module.End.mul_apply,Module.End.natCast_apply, map_nsmul, Pi.smul_apply,nsmul_eq_mul]
  rw [sum_eq_single_of_mem k (mem_range.mpr (by omega))]
  · rw [he,show 2*k-k = k by omega,pairs,comm.mul_pow]
  · intro i _ hi
    rw [he,mixed_zero _ _ _ (by omega),mul_zero]

theorem paired (k : ℕ) (v : V ι) :
    (pairs^k : Op ι) delta v = if charge v = 0 then
      ((step 0)^(2*k) : Op ι) delta v / ((2*k).choose k : ℚ) else 0 := by
  split
  · rename_i h
    have hn : ((2*k).choose k : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (show k ≤ 2*k by omega)).ne'
    rw [balanced k v h, mul_div_cancel_left₀ _ hn]
  · exact pairs_zero _ _ (by assumption)

end A60.Words
end
