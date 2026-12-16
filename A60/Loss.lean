import A60.ThirtyFive

/-! Joint contribution of one short relation to mass and signed moments. -/

noncomputable section
namespace A60.Loss
open Words Words.Table Finset Bands Pentads EvenCase
variable {m N t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

def amount (s : ℚ) (r : V (Fin m)) :=
  |evenValue m s (shape r)| + ordered (paired s r)/2

def aggregate (n k c₀₀ c₀₁ c₁₀ c₁₁ d₀ d₁ : ℚ) :=
  (n-k)*(n-k-1)*c₀₀ + (n-k)*k*(c₀₁+c₁₀) + k*(k-1)*c₁₁ + (n-k)*d₀+k*d₁

def formula (n s k : ℚ) (L : Shape) :=
  |evenValue n s L| + aggregate n k (cross n s L 0 0) (cross n s L 0 1)
    (cross n s L 1 0) (cross n s L 1 1) (axial n s L 0) (axial n s L 1)/2

theorem cross_sign (n s : ℚ) (L : Shape) (x y : ℤ) :
    cross n s L (-x) y = cross n s L x y ∧ cross n s L x (-y) = cross n s L x y := by
  simp only [cross,neg_neg]
  constructor <;> ring

theorem axial_sign (n s : ℚ) (L : Shape) (x : ℤ) :
    axial n s L (-x) = axial n s L x := by
  simp only [axial,neg_neg]
  ring

def mark (x : ℤ) : ℤ := if x = 0 then 0 else 1

theorem cross_mark (n s : ℚ) (L : Shape) (x y : ℤ) (hx : x.natAbs ≤ 1) (hy : y.natAbs ≤ 1) :
    cross n s L x y = cross n s L (mark x) (mark y) := by
  trans cross n s L (mark x) y
  · rcases (show x = 0 ∨ x = 1 ∨ x = -1 by omega) with rfl|rfl|rfl
    · rfl
    · rfl
    · exact (cross_sign n s L 1 y).1
  · rcases (show y = 0 ∨ y = 1 ∨ y = -1 by omega) with rfl|rfl|rfl
    · rfl
    · rfl
    · exact (cross_sign n s L _ 1).2

theorem axial_mark (n s : ℚ) (L : Shape) (x : ℤ) (hx : x.natAbs ≤ 1) :
    axial n s L x = axial n s L (mark x) := by
  rcases (show x = 0 ∨ x = 1 ∨ x = -1 by omega) with rfl|rfl|rfl
  · rfl
  · rfl
  · exact axial_sign n s L 1

theorem sum_mark (r : V (Fin m)) (hu : ∀ i, (r i).natAbs ≤ 1) (f : ℤ → ℚ) :
    ∑ i, f (mark (r i)) = (m-(weight r:ℚ))*f 0+weight r*f 1 := by
  have h (i : Fin m) : f (mark (r i)) = f 0+((r i).natAbs:ℚ)*(f 1-f 0) := by
    by_cases hi : r i = 0
    · simp [hi,mark]
    · rw [show (r i).natAbs = 1 by have := hu i;omega,mark,if_neg hi]
      push_cast
      ring
  simp only [h,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_mul,
    weight,Nat.cast_sum]
  ring

theorem formula_eq (r : V (Fin m)) (hu : ∀ i, (r i).natAbs ≤ 1) (s : ℚ) :
    amount s r = formula m s (weight r) (shape r) := by
  let c := cross m s (shape r)
  let d := axial m s (shape r)
  let f := fun i j => c (mark (r i)) (mark (r j))
  have h₁ : Triples.off (twoTests (paired s r)) = Triples.off f :=
    Triples.off_congr fun i j hij => (cross_eq s r hij).trans (cross_mark _ _ _ _ _ (hu i) (hu j))
  have h₂ : (∑ i, loops (paired s r) i) = ∑ i, d (mark (r i)) :=
    sum_congr rfl fun i _ => (axial_eq _ _ _).trans (axial_mark _ _ _ _ (hu i))
  have h₃ (i : Fin m) : (∑ j, f i j) =
      (m-(weight r:ℚ))*c (mark (r i)) 0 + weight r*c (mark (r i)) 1 :=
    sum_mark r hu (c (mark (r i)))
  rw [amount,ordered,h₁,h₂,Triples.off_eq]
  simp only [h₃]
  rw [sum_mark r hu (fun x => (m-(weight r:ℚ))*c x 0+weight r*c x 1),
    sum_mark r hu (fun x => c x x),sum_mark r hu d]
  unfold formula aggregate
  dsimp only [c,d]
  ring

end A60.Loss
end

noncomputable section
namespace A60.Loss
open Words Words.Table Finset Bands Pentads EvenCase
variable {m N t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

def support5 := M [1,1,1,1,1]

theorem eval5_0 (n s : ℚ) : evenValue n s support5 = evenValue n s (M [1,1,1,1,1]) := by
  rw [show support5 = M [1,1,1,1,1] by decide +kernel]

theorem eval5_1 (n s : ℚ) : evenValue n s (oneShift support5 0) = evenValue n s (M [1,1,1,1,1,1]) := by
  rw [show (oneShift support5 0) = M [1,1,1,1,1,1] by decide +kernel]

theorem eval5_2 (n s : ℚ) : evenValue n s (dblShift support5 0) = evenValue n s (M [1,1,1,1,1,2]) := by
  rw [show (dblShift support5 0) = M [1,1,1,1,1,2] by decide +kernel]

theorem eval5_3 (n s : ℚ) : evenValue n s (pairShift support5 0 0) = evenValue n s (M [1,1,1,1,1,1,1]) := by
  rw [show (pairShift support5 0 0) = M [1,1,1,1,1,1,1] by decide +kernel]

theorem eval5_4 (n s : ℚ) : evenValue n s (pairShift support5 0 1) = evenValue n s (M [1,1,1,1,1]) := by
  rw [show (pairShift support5 0 1) = M [1,1,1,1,1] by decide +kernel]

theorem eval5_5 (n s : ℚ) : evenValue n s (pairShift support5 0 (-1)) = evenValue n s (M [1,1,1,1,1,2]) := by
  rw [show (pairShift support5 0 (-1)) = M [1,1,1,1,1,2] by decide +kernel]

theorem eval5_6 (n s : ℚ) : evenValue n s (oneShift support5 1) = evenValue n s (M [1,1,1,1]) := by
  rw [show (oneShift support5 1) = M [1,1,1,1] by decide +kernel]

theorem eval5_7 (n s : ℚ) : evenValue n s (dblShift support5 1) = evenValue n s (M [1,1,1,1,1]) := by
  rw [show (dblShift support5 1) = M [1,1,1,1,1] by decide +kernel]

theorem eval5_8 (n s : ℚ) : evenValue n s (pairShift support5 1 0) = evenValue n s (M [1,1,1,1,1]) := by
  rw [show (pairShift support5 1 0) = M [1,1,1,1,1] by decide +kernel]

theorem eval5_9 (n s : ℚ) : evenValue n s (pairShift support5 1 1) = evenValue n s (M [1,1,1]) := by
  rw [show (pairShift support5 1 1) = M [1,1,1] by decide +kernel]

theorem eval5_10 (n s : ℚ) : evenValue n s (pairShift support5 1 (-1)) = evenValue n s (M [1,1,1,2]) := by
  rw [show (pairShift support5 1 (-1)) = M [1,1,1,2] by decide +kernel]

theorem eval5_11 (n s : ℚ) : evenValue n s (oneShift support5 (-1)) = evenValue n s (M [1,1,1,1,2]) := by
  rw [show (oneShift support5 (-1)) = M [1,1,1,1,2] by decide +kernel]

theorem eval5_12 (n s : ℚ) : evenValue n s (dblShift support5 (-1)) = evenValue n s (M [1,1,1,1,3]) := by
  rw [show (dblShift support5 (-1)) = M [1,1,1,1,3] by decide +kernel]

theorem eval5_13 (n s : ℚ) : evenValue n s (pairShift support5 (-1) 0) = evenValue n s (M [1,1,1,1,1,2]) := by
  rw [show (pairShift support5 (-1) 0) = M [1,1,1,1,1,2] by decide +kernel]

theorem eval5_14 (n s : ℚ) : evenValue n s (pairShift support5 (-1) 1) = evenValue n s (M [1,1,1,2]) := by
  rw [show (pairShift support5 (-1) 1) = M [1,1,1,2] by decide +kernel]

theorem eval5_15 (n s : ℚ) : evenValue n s (pairShift support5 (-1) (-1)) = evenValue n s (M [1,1,1,2,2]) := by
  rw [show (pairShift support5 (-1) (-1)) = M [1,1,1,2,2] by decide +kernel]

end A60.Loss
end

noncomputable section
namespace A60.Loss
open Words Words.Table Finset Bands Pentads EvenCase
variable {m N t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

def support7 := M [1,1,1,1,1,1,1]

theorem eval7_0 (n s : ℚ) : evenValue n s support7 = evenValue n s (M [1,1,1,1,1,1,1]) := by
  rw [show support7 = M [1,1,1,1,1,1,1] by decide +kernel]

theorem eval7_1 (n s : ℚ) : evenValue n s (oneShift support7 0) = evenValue n s (M [1,1,1,1,1,1,1,1]) := by
  rw [show (oneShift support7 0) = M [1,1,1,1,1,1,1,1] by decide +kernel]

theorem eval7_2 (n s : ℚ) : evenValue n s (dblShift support7 0) = 0 := by
  exact beyond n s _ (by decide +kernel)

theorem eval7_3 (n s : ℚ) : evenValue n s (pairShift support7 0 0) = 0 := by
  exact beyond n s _ (by decide +kernel)

theorem eval7_4 (n s : ℚ) : evenValue n s (pairShift support7 0 1) = evenValue n s (M [1,1,1,1,1,1,1]) := by
  rw [show (pairShift support7 0 1) = M [1,1,1,1,1,1,1] by decide +kernel]

theorem eval7_5 (n s : ℚ) : evenValue n s (pairShift support7 0 (-1)) = 0 := by
  exact beyond n s _ (by decide +kernel)

theorem eval7_6 (n s : ℚ) : evenValue n s (oneShift support7 1) = evenValue n s (M [1,1,1,1,1,1]) := by
  rw [show (oneShift support7 1) = M [1,1,1,1,1,1] by decide +kernel]

theorem eval7_7 (n s : ℚ) : evenValue n s (dblShift support7 1) = evenValue n s (M [1,1,1,1,1,1,1]) := by
  rw [show (dblShift support7 1) = M [1,1,1,1,1,1,1] by decide +kernel]

theorem eval7_8 (n s : ℚ) : evenValue n s (pairShift support7 1 0) = evenValue n s (M [1,1,1,1,1,1,1]) := by
  rw [show (pairShift support7 1 0) = M [1,1,1,1,1,1,1] by decide +kernel]

theorem eval7_9 (n s : ℚ) : evenValue n s (pairShift support7 1 1) = evenValue n s (M [1,1,1,1,1]) := by
  rw [show (pairShift support7 1 1) = M [1,1,1,1,1] by decide +kernel]

theorem eval7_10 (n s : ℚ) : evenValue n s (pairShift support7 1 (-1)) = evenValue n s (M [1,1,1,1,1,2]) := by
  rw [show (pairShift support7 1 (-1)) = M [1,1,1,1,1,2] by decide +kernel]

theorem eval7_11 (n s : ℚ) : evenValue n s (oneShift support7 (-1)) = evenValue n s (M [1,1,1,1,1,1,2]) := by
  rw [show (oneShift support7 (-1)) = M [1,1,1,1,1,1,2] by decide +kernel]

theorem eval7_12 (n s : ℚ) : evenValue n s (dblShift support7 (-1)) = 0 := by
  exact beyond n s _ (by decide +kernel)

theorem eval7_13 (n s : ℚ) : evenValue n s (pairShift support7 (-1) 0) = 0 := by
  exact beyond n s _ (by decide +kernel)

theorem eval7_14 (n s : ℚ) : evenValue n s (pairShift support7 (-1) 1) = evenValue n s (M [1,1,1,1,1,2]) := by
  rw [show (pairShift support7 (-1) 1) = M [1,1,1,1,1,2] by decide +kernel]

theorem eval7_15 (n s : ℚ) : evenValue n s (pairShift support7 (-1) (-1)) = 0 := by
  exact beyond n s _ (by decide +kernel)

end A60.Loss
end

noncomputable section
namespace A60.Loss
open Words Words.Table Finset Bands Pentads EvenCase
variable {m N t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

def support8 := M [1,1,1,1,1,1,1,1]

theorem eval8_0 (n s : ℚ) : evenValue n s support8 = evenValue n s (M [1,1,1,1,1,1,1,1]) := by
  rw [show support8 = M [1,1,1,1,1,1,1,1] by decide +kernel]

theorem eval8_1 (n s : ℚ) : evenValue n s (oneShift support8 0) = 0 := by
  exact beyond n s _ (by decide +kernel)

theorem eval8_2 (n s : ℚ) : evenValue n s (dblShift support8 0) = 0 := by
  exact beyond n s _ (by decide +kernel)

theorem eval8_3 (n s : ℚ) : evenValue n s (pairShift support8 0 0) = 0 := by
  exact beyond n s _ (by decide +kernel)

theorem eval8_4 (n s : ℚ) : evenValue n s (pairShift support8 0 1) = evenValue n s (M [1,1,1,1,1,1,1,1]) := by
  rw [show (pairShift support8 0 1) = M [1,1,1,1,1,1,1,1] by decide +kernel]

theorem eval8_5 (n s : ℚ) : evenValue n s (pairShift support8 0 (-1)) = 0 := by
  exact beyond n s _ (by decide +kernel)

theorem eval8_6 (n s : ℚ) : evenValue n s (oneShift support8 1) = evenValue n s (M [1,1,1,1,1,1,1]) := by
  rw [show (oneShift support8 1) = M [1,1,1,1,1,1,1] by decide +kernel]

theorem eval8_7 (n s : ℚ) : evenValue n s (dblShift support8 1) = evenValue n s (M [1,1,1,1,1,1,1,1]) := by
  rw [show (dblShift support8 1) = M [1,1,1,1,1,1,1,1] by decide +kernel]

theorem eval8_8 (n s : ℚ) : evenValue n s (pairShift support8 1 0) = evenValue n s (M [1,1,1,1,1,1,1,1]) := by
  rw [show (pairShift support8 1 0) = M [1,1,1,1,1,1,1,1] by decide +kernel]

theorem eval8_9 (n s : ℚ) : evenValue n s (pairShift support8 1 1) = evenValue n s (M [1,1,1,1,1,1]) := by
  rw [show (pairShift support8 1 1) = M [1,1,1,1,1,1] by decide +kernel]

theorem eval8_10 (n s : ℚ) : evenValue n s (pairShift support8 1 (-1)) = evenValue n s (M [1,1,1,1,1,1,2]) := by
  rw [show (pairShift support8 1 (-1)) = M [1,1,1,1,1,1,2] by decide +kernel]

theorem eval8_11 (n s : ℚ) : evenValue n s (oneShift support8 (-1)) = 0 := by
  exact beyond n s _ (by decide +kernel)

theorem eval8_12 (n s : ℚ) : evenValue n s (dblShift support8 (-1)) = 0 := by
  exact beyond n s _ (by decide +kernel)

theorem eval8_13 (n s : ℚ) : evenValue n s (pairShift support8 (-1) 0) = 0 := by
  exact beyond n s _ (by decide +kernel)

theorem eval8_14 (n s : ℚ) : evenValue n s (pairShift support8 (-1) 1) = evenValue n s (M [1,1,1,1,1,1,2]) := by
  rw [show (pairShift support8 (-1) 1) = M [1,1,1,1,1,1,2] by decide +kernel]

theorem eval8_15 (n s : ℚ) : evenValue n s (pairShift support8 (-1) (-1)) = 0 := by
  exact beyond n s _ (by decide +kernel)

end A60.Loss
end

noncomputable section
namespace A60.Loss
open Words Words.Table Finset Bands Pentads EvenCase
variable {m N t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

def support9 := M [1,1,1,1,1,1,1,1,1]

theorem eval9_0 (n s : ℚ) : evenValue n s support9 = 0 := by
  exact beyond n s _ (by decide +kernel)

theorem eval9_1 (n s : ℚ) : evenValue n s (oneShift support9 0) = 0 := by
  exact beyond n s _ (by decide +kernel)

theorem eval9_2 (n s : ℚ) : evenValue n s (dblShift support9 0) = 0 := by
  exact beyond n s _ (by decide +kernel)

theorem eval9_3 (n s : ℚ) : evenValue n s (pairShift support9 0 0) = 0 := by
  exact beyond n s _ (by decide +kernel)

theorem eval9_4 (n s : ℚ) : evenValue n s (pairShift support9 0 1) = 0 := by
  exact beyond n s _ (by decide +kernel)

theorem eval9_5 (n s : ℚ) : evenValue n s (pairShift support9 0 (-1)) = 0 := by
  exact beyond n s _ (by decide +kernel)

theorem eval9_6 (n s : ℚ) : evenValue n s (oneShift support9 1) = evenValue n s (M [1,1,1,1,1,1,1,1]) := by
  rw [show (oneShift support9 1) = M [1,1,1,1,1,1,1,1] by decide +kernel]

theorem eval9_7 (n s : ℚ) : evenValue n s (dblShift support9 1) = 0 := by
  exact beyond n s _ (by decide +kernel)

theorem eval9_8 (n s : ℚ) : evenValue n s (pairShift support9 1 0) = 0 := by
  exact beyond n s _ (by decide +kernel)

theorem eval9_9 (n s : ℚ) : evenValue n s (pairShift support9 1 1) = evenValue n s (M [1,1,1,1,1,1,1]) := by
  rw [show (pairShift support9 1 1) = M [1,1,1,1,1,1,1] by decide +kernel]

theorem eval9_10 (n s : ℚ) : evenValue n s (pairShift support9 1 (-1)) = 0 := by
  exact beyond n s _ (by decide +kernel)

theorem eval9_11 (n s : ℚ) : evenValue n s (oneShift support9 (-1)) = 0 := by
  exact beyond n s _ (by decide +kernel)

theorem eval9_12 (n s : ℚ) : evenValue n s (dblShift support9 (-1)) = 0 := by
  exact beyond n s _ (by decide +kernel)

theorem eval9_13 (n s : ℚ) : evenValue n s (pairShift support9 (-1) 0) = 0 := by
  exact beyond n s _ (by decide +kernel)

theorem eval9_14 (n s : ℚ) : evenValue n s (pairShift support9 (-1) 1) = 0 := by
  exact beyond n s _ (by decide +kernel)

theorem eval9_15 (n s : ℚ) : evenValue n s (pairShift support9 (-1) (-1)) = 0 := by
  exact beyond n s _ (by decide +kernel)

end A60.Loss
end

noncomputable section
namespace A60.Loss
open Words Words.Table Finset Bands Pentads EvenCase
variable {m N t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

def cost5 (n s : ℚ) := if s = 0 then 31680*n^2+191520*n-369600 else 175680*n^2+346080*n-1792560

set_option maxHeartbeats 1200000 in
theorem pay5 (n s : ℚ) (hn : 5 ≤ n) (hs : s = 0 ∨ s = 1) :
    formula n s 5 support5 = cost5 n s := by
  rcases hs with rfl|rfl <;>
    simp only [formula,cross,axial,neg_zero,eval5_0,eval5_1,eval5_2,eval5_3,eval5_4,
      eval5_5,eval5_6,eval5_7,eval5_8,eval5_9,eval5_10,
      eval5_11,eval5_12,eval5_13,eval5_14,eval5_15,
      full_11111,full_111111,full_111112,full_1111111,full_1111,full_111,full_1112,full_11112,full_11113,full_11122 ] <;>
    norm_num [aggregate,cost5] <;> ring_nf
  · rw [abs_of_nonneg (by nlinarith : 0 ≤ 114240 - n * 10080 + n ^ 2 * 6336)]
    ring
  · rw [abs_of_nonneg (by nlinarith : 0 ≤ 60816 - n * 10080 + n ^ 2 * 6336),
      abs_of_nonneg (by nlinarith : 0 ≤ 75600 - n * 10080 + n ^ 2 * 6336)]
    ring

end A60.Loss
end

noncomputable section
namespace A60.Loss
open Words Words.Table Finset Bands Pentads EvenCase
variable {m N t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

def cost7 (n s : ℚ) := if s = 0 then 80640*n+423360 else 645120*n-524160

set_option maxHeartbeats 1200000 in
theorem pay7 (n s : ℚ) (hs : s = 0 ∨ s = 1) :
    formula n s 7 support7 = cost7 n s := by
  rcases hs with rfl|rfl <;>
    simp only [formula,cross,axial,neg_zero,eval7_0,eval7_1,eval7_2,eval7_3,eval7_4,
      eval7_5,eval7_6,eval7_7,eval7_8,eval7_9,eval7_10,
      eval7_11,eval7_12,eval7_13,eval7_14,eval7_15,
      full_1111111,full_11111111,full_111111,full_11111,full_111112,full_1111112 ] <;>
    norm_num [aggregate,cost7] <;> ring_nf

def cost8 (n s : ℚ) := if s = 0 then 645120*n-282240 else 645120*n-524160

set_option maxHeartbeats 1200000 in
theorem pay8 (n s : ℚ) (hs : s = 0 ∨ s = 1) :
    formula n s 8 support8 = cost8 n s := by
  rcases hs with rfl|rfl <;>
    simp only [formula,cross,axial,neg_zero,eval8_0,eval8_1,eval8_2,eval8_3,eval8_4,
      eval8_5,eval8_6,eval8_7,eval8_8,eval8_9,eval8_10,
      eval8_11,eval8_12,eval8_13,eval8_14,eval8_15,
      full_11111111,full_1111111,full_111111,full_1111112 ] <;>
    norm_num [aggregate,cost8] <;> ring_nf

def cost9 (_n s : ℚ) := if s = 0 then 362880 else 1814400

set_option maxHeartbeats 1200000 in
theorem pay9 (n s : ℚ) (hs : s = 0 ∨ s = 1) :
    formula n s 9 support9 = cost9 n s := by
  rcases hs with rfl|rfl <;>
    simp only [formula,cross,axial,neg_zero,eval9_0,eval9_1,eval9_2,eval9_3,eval9_4,
      eval9_5,eval9_6,eval9_7,eval9_8,eval9_9,eval9_10,
      eval9_11,eval9_12,eval9_13,eval9_14,eval9_15,
      full_11111111,full_1111111 ] <;>
    norm_num [aggregate,cost9]

end A60.Loss
end

noncomputable section
namespace A60.Loss
open Words Words.Table Finset Bands Pentads EvenCase
variable {m N t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

open Triples (wt_minus wt_plus hit hit_ge hit_nonneg test_weight leading)

theorem edge (s : ℚ) (v : V (Fin m)) (hv : 8 ≤ weight v) :
    |evenValue m s (shape v)| ≤ 40320 := by
  have hh := leading s 8 v hv
  rw [step_walks,Fintype.card_fin] at hh
  have hs := shape_sum v
  rw [evenValue,cutoff _ _ 6 _ (by omega),cutoff _ _ 4 _ (by omega),
    cutoff _ _ 2 _ (by omega),cutoff _ _ 0 _ (by omega)]
  norm_num [Nat.factorial] at hh
  simpa using hh

theorem ten_plus (s : ℚ) (v : V (Fin m)) (hw : weight v = 10)
    {i j : Fin m} (h : i ≠ j) :
    |response s v (unit i+unit j)| ≤ hit v i * hit v j * 40320 := by
  have he := test_weight v i j
  rw [show unit i j = 0 from if_neg h.symm,sub_zero] at he
  unfold response
  by_cases ht : 8 < weight (unit i+unit j-v)
  · rw [beyond _ _ _ (by rwa [shape_sum]),abs_zero]
    exact mul_nonneg (mul_nonneg (hit_nonneg _ _) (hit_nonneg _ _)) (by norm_num)
  · have hi : 1 ≤ hit v i := by simpa using hit_ge v i 1 (by omega)
    have hj : 1 ≤ hit v j := by simpa using hit_ge v j 1 (by omega)
    have hl := edge s (unit i+unit j-v) (by omega)
    nlinarith

theorem ten_minus (s : ℚ) (v : V (Fin m)) (hw : weight v = 10)
    {i j : Fin m} (h : i ≠ j) :
    |response s v (unit i-unit j)| ≤ hit v i * hit (-v) j * 40320 := by
  have ha := wt_minus v i
  have hb := wt_plus (v-unit i) j
  rw [Pi.sub_apply,show unit i j = 0 from if_neg h.symm,sub_zero] at hb
  have he : weight (unit i-unit j-v) = weight (v-unit i+unit j) := by
    rw [← weight_neg,show -(unit i-unit j-v) = v-unit i+unit j by abel]
  unfold response
  by_cases ht : 8 < weight (unit i-unit j-v)
  · rw [beyond _ _ _ (by rwa [shape_sum]),abs_zero]
    exact mul_nonneg (mul_nonneg (hit_nonneg _ _) (hit_nonneg _ _)) (by norm_num)
  · have hi : 1 ≤ hit v i := by simpa using hit_ge v i 1 (by omega)
    have hj : 1 ≤ hit (-v) j := by simpa using hit_ge (-v) j 1 (by rw [Pi.neg_apply];omega)
    have hl := edge s (unit i-unit j-v) (by omega)
    nlinarith

def extent (v : V (Fin m)) (i : Fin m) : ℚ := ((v i).natAbs : ℚ)

theorem extent_eq (v : V (Fin m)) (i : Fin m) :
    extent v i = hit v i + hit (-v) i := by
  unfold extent hit
  rw [Pi.neg_apply]
  rw [← Int.cast_natCast,← Int.cast_add,show ((v i).natAbs:ℤ) = max (v i) 0 + max (-v i) 0 by omega]

theorem ten_cross_bound (s : ℚ) (v : V (Fin m)) (hw : weight v = 10)
    {i j : Fin m} (h : i ≠ j) :
    twoTests (paired s v) i j ≤ extent v i*extent v j*40320 := by
  have h' : weight (-v) = 10 := by simpa using hw
  rw [twoTests,Pentads.paired,Pentads.paired,← response_flip,← response_flip,extent_eq,extent_eq]
  have hh := ten_minus s (-v) h' h
  rw [neg_neg] at hh
  linarith [ten_minus s v hw h,ten_plus s v hw h,ten_plus s (-v) h' h]

end A60.Loss
end

noncomputable section
namespace A60.Loss
open Words Words.Table Finset Bands Pentads EvenCase
variable {m N t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

open Triples (hit hit_ge test_weight)

theorem ten_dbl (s : ℚ) (v : V (Fin m)) (hw : weight v = 10) (i : Fin m) :
    2*|response s v (unit i+unit i)| ≤ hit v i*(hit v i-1)*40320 := by
  have h := test_weight v i i
  rw [show unit i i = 1 from if_pos rfl] at h
  unfold response
  by_cases h₂ : 2 ≤ v i
  · have he := edge s (unit i+unit i-v) (by omega)
    have h2 : 2 ≤ hit v i := by simpa using hit_ge v i 2 h₂
    nlinarith
  · rw [beyond _ _ _ (by rw [shape_sum];omega),abs_zero]
    have h' : hit v i = 0 ∨ hit v i = 1 := by
      have ha : max (v i) 0 = 0 ∨ max (v i) 0 = 1 := by omega
      rcases ha with h'|h' <;> simp [Triples.hit,h']
    rcases h' with h'|h' <;> norm_num [h']

theorem ten_loop (s : ℚ) (v : V (Fin m)) (hw : weight v = 10) (i : Fin m) :
    loops (paired s v) i ≤ extent v i*(extent v i-1)*40320 := by
  have hz (u : V (Fin m)) (hu : weight u = 10) : response s u (unit i) = 0 := by
    unfold response
    have he := weight_sub (unit i) (unit i-u)
    rw [sub_sub_cancel,weight_unit] at he
    apply beyond
    rw [shape_sum]
    omega
  have h' : weight (-v) = 10 := by simpa using hw
  rw [loops,Pentads.paired,Pentads.paired,← response_flip,← response_flip,hz _ hw,hz _ h',extent_eq]
  simp only [abs_zero,add_zero]
  have hnn := mul_nonneg (Triples.hit_nonneg v i) (Triples.hit_nonneg (-v) i)
  linarith [ten_dbl s v hw i,ten_dbl s (-v) h' i]

theorem pay_ten (s : ℚ) (v : V (Fin m)) (hw : weight v = 10) :
    amount s v ≤ 1814400 := by
  let f := fun i j => extent v i*extent v j*40320
  have hc : Triples.off (twoTests (paired s v)) ≤ Triples.off f :=
    sum_le_sum fun i _ => sum_le_sum fun j hj => ten_cross_bound s v hw (mem_erase.mp hj).1.symm
  have ha : ∑ i, loops (paired s v) i ≤ ∑ i, (f i i-extent v i*40320) := by
    apply sum_le_sum
    intro i _
    refine (ten_loop s v hw i).trans_eq ?_
    unfold f
    ring
  have h : ∑ i, extent v i = 10 := by
    unfold extent
    rw [← Nat.cast_sum,show (∑ i, (v i).natAbs) = 10 from hw]
    norm_num
  have he : ∑ i, ∑ j, f i j = 4032000 := by
    simp only [f,← sum_mul,← mul_sum,h]
    norm_num
  rw [Triples.off_eq f,he] at hc
  rw [sum_sub_distrib,← sum_mul _ (extent v),h] at ha
  rw [amount,beyond _ _ _ (by rw [shape_sum,hw];decide),abs_zero,ordered]
  linarith

end A60.Loss
end

noncomputable section
namespace A60.Loss
open Words Words.Table Finset Bands Pentads EvenCase
variable {m N t : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

def Legal (r : V (Fin m)) : Prop := weight r = 10 ∨
  ((weight r = 5 ∨ weight r = 7 ∨ weight r = 8 ∨ weight r = 9) ∧ ∀ i, (r i).natAbs ≤ 1)

def tariff (n s : ℚ) (k : ℕ) :=
  if k = 5 then cost5 n s else if k = 7 then cost7 n s else
  if k = 8 then cost8 n s else if k = 9 then cost9 n s else 1814400

theorem bill (hm : 5 ≤ m) {s : ℚ} (hs : s = 0 ∨ s = 1) (v : V (Fin m)) (h : Legal v) :
    amount s v ≤ tariff m s (weight v) := by
  rcases h with hw|⟨hw,hu⟩
  · rw [hw]
    exact pay_ten _ _ hw
  rw [formula_eq v hu,unit_shape hu]
  rcases hw with h|h|h|h <;> rw [h] <;> apply le_of_eq
  · rw [show (5:ℕ) • ({1}:Shape) = support5 by decide +kernel]
    exact pay5 _ s (by exact_mod_cast hm) hs
  · rw [show (7:ℕ) • ({1}:Shape) = support7 by decide +kernel]
    exact pay7 _ s hs
  · rw [show (8:ℕ) • ({1}:Shape) = support8 by decide +kernel]
    exact pay8 _ s hs
  · rw [show (9:ℕ) • ({1}:Shape) = support9 by decide +kernel]
    exact pay9 _ s hs

def combinedCost (R : Finset (V (Fin m))) (s : ℚ) : ℚ :=
  (∑ r ∈ R, response s r 0) + budget (fun v => |∑ r ∈ R, response s r v|)

theorem combined_eq (s : ℚ) :
    combinedCost (short w) s = residue w s 0 + cost w s := rfl

theorem combined_bound (R : Finset (V (Fin m))) (s : ℚ) (hr : ∀ v, -v ∈ R ↔ v ∈ R) :
    combinedCost R s ≤ ∑ v ∈ R, amount s v := by
  rw [combinedCost]
  simp only [amount,sum_add_distrib,← Finset.sum_div]
  apply add_le_add
  · apply sum_le_sum
    intro v _
    rw [response,zero_sub,shape_neg]
    exact le_abs_self _
  · linarith [even_errors s R hr]

theorem combined_union (R U : Finset (V (Fin m))) (s : ℚ) (h : Disjoint R U) :
    combinedCost (R ∪ U) s ≤ combinedCost R s + combinedCost U s := by
  rw [combinedCost,combinedCost,combinedCost,sum_union h,add_add_add_comm]
  apply add_le_add le_rfl
  rw [budget,budget,budget,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [sum_union h,← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by decide)

theorem tariff_bound (R : Finset (V (Fin m))) (hm : 5 ≤ m) (s : ℚ) (hs : s = 0 ∨ s = 1)
    (hr : ∀ v, -v ∈ R ↔ v ∈ R) (hl : ∀ v ∈ R, Legal v) :
    combinedCost R s ≤ ∑ v ∈ R, tariff m s (weight v) :=
  (combined_bound R s hr).trans (sum_le_sum fun v hv => bill hm hs _ (hl v hv))

theorem regular (h : ∀ v ∈ short w, Legal v) : Regular w := by
  intro v hv
  rcases h v hv with hw|⟨hw,hu⟩
  · exact Or.inl (by omega)
  · by_cases h₀ : weight v = 5
    · exact Or.inr ⟨h₀,hu⟩
    · exact Or.inl (by omega)

theorem four (h : Regular w) : FreeFour w 1 := by
  intro v hv _ hz
  by_contra h0
  rcases h v (mem_short.mpr ⟨by omega,hz,h0⟩) with h7|⟨h5,_⟩ <;> omega

theorem sufficient {s g : ℚ} (hs : s = 0 ∨ s = 1) (hg : 0 < g) (hm : 2 ≤ m)
    (hn : 0 < N) (h : Regular w)
    (hc : massF m s g + 2*m*|err m s| + combinedCost (short w) s < N*scaleD m s) :
    RationalChecks (request w : Test m 1 → _)
      (requested (Checks.goal N) (Checks.goal N) (s*Checks.goal N))
      (Multiplier.evenSeed w s g (adjust m s)).asRecipe (N*scaleD m s) := by
  apply h.checks (four h) hm hn s g hs hg
  unfold Enough
  rwa [add_add_add_comm,← combined_eq]

end A60.Loss
end
