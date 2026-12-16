import Mathlib.Tactic

/-!
Inequalities (9), (10) and (11) of A60.tex. They are proved on the entire
real half-lines. The inputs are the expanded Fourier and counting formulas
in the paper, whose combinatorial derivation is separate.
-/
noncomputable section
namespace A60.Tail

def u5 (n : ℝ) := 2*n/5+2
def u7 (n : ℝ) := 2*n/7+2
def u10 (n : ℝ) := (u5 n)^2/2+2*n+100

def evenCost (n w5 w7 w8 w9 : ℝ) :=
  u5 n*w5 + u7 n*w7 + 22*w8 + 14*w9 + u10 n*1814400

def mass₀ (n : ℝ) := 15888*n^4-1584*n^3+1260*n^2-2310*n
def d₀ (n : ℝ) := 4864*n^3+6336*n^2-14560*n+31920
def a₀ (n : ℝ) := -2432*n^3-2112*n^2+5600*n-6384 + d₀ n
def cost₀ (n : ℝ) :=
  evenCost n (31680*n^2+191520*n-369600) (80640*n+423360) (645120*n-282240) 362880

def mass₁ (n : ℝ) := 15888*n^4-4016*n^3+1524*n^2-490*n+1
def d₁ (n : ℝ) := 4864*n^3+3168*n^2-9520*n+15064
def a₁ (n : ℝ) := -2432*n^3-528*n^2+3080*n-2296 + d₁ n
def single (n : ℝ) := -4864*n^3-2112*n^2+7840*n-7160 + d₁ n
def cost₁ (n : ℝ) :=
  evenCost n (175680*n^2+346080*n-1792560) (645120*n-524160) (645120*n-524160) 1814400

theorem even_zero (n : ℝ) (h : 38 ≤ n) :
    0 < d₀ n ∧ 0 < a₀ n ∧
    mass₀ n + a₀ n*(64+2*n)/16 + cost₀ n < (4*n-1)*d₀ n := by
  obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le h
  unfold mass₀ a₀ cost₀ evenCost u10 u7 u5 d₀
  refine ⟨?_, ?_, sub_pos.mp ?_⟩ <;> ring_nf <;> positivity

theorem even_one (n : ℝ) (h : 38 ≤ n) :
    0 < d₁ n ∧ 0 < a₁ n ∧
    mass₁ n + a₁ n*(64+2*n)/16 + 2*n*|single n| + cost₁ n < (4*n-1)*d₁ n := by
  obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le h
  rw [abs_of_nonneg (show 0 ≤ single (38+x) by unfold single d₁; ring_nf; positivity)]
  unfold mass₁ a₁ cost₁ evenCost u10 u7 u5 single d₁
  refine ⟨?_, ?_, sub_pos.mp ?_⟩ <;> ring_nf <;> positivity

def oddMass (m : ℝ) := 110*m^4-23*m^3+10*m^2-33*m
def oddD (m : ℝ) := 64*m^3+74*m^2-142*m+456
def oddCost (m : ℝ) := 22*(16*(72*m+1728)+(16*m+1)*576)+u10 m*25*576

theorem odd_ordinary (m : ℝ) (h : 32 ≤ m) :
    0 < oddD m ∧ oddMass m + oddCost m < 2*m*oddD m := by
  obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le h
  unfold oddD oddMass oddCost u10 u5
  refine ⟨?_, sub_pos.mp ?_⟩ <;> ring_nf <;> positivity

def r₀ (t : ℝ) := -216*t^3-1584*t^2+1800*t
def withinTriple (t : ℝ) := 360*t^2-3120*t+2760
def betweenTriples (t : ℝ) := 972*t^2-4488*t+11372
def freeSlot (t : ℝ) := 360*t^2-3024*t+2664
def tripleD (t : ℝ) := oddD (3*t+1)-betweenTriples t
def tripleCost (t : ℝ) :=
  6*t*(|withinTriple t - betweenTriples t| + |freeSlot t - betweenTriples t|) +
    32*(10*(72*(3*t+1)+1728)+5*(3*t+1)*576)+12*t*15*576

theorem odd_triples (t : ℝ) (h : 11 ≤ t) :
    0 < tripleD t ∧
    oddMass (3*t+1) + r₀ t + tripleCost t < 2*(3*t+1)*tripleD t := by
  obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le h
  have h₁ : withinTriple (11+x) ≤ betweenTriples (11+x) := by
    apply sub_nonneg.mp
    unfold withinTriple betweenTriples
    ring_nf
    positivity
  have h₂ : freeSlot (11+x) ≤ betweenTriples (11+x) := by
    apply sub_nonneg.mp
    unfold freeSlot betweenTriples
    ring_nf
    positivity
  unfold tripleCost
  rw [abs_of_nonpos (sub_nonpos.mpr h₁), abs_of_nonpos (sub_nonpos.mpr h₂)]
  unfold tripleD oddD oddMass r₀ withinTriple freeSlot betweenTriples
  refine ⟨?_, sub_pos.mp ?_⟩ <;> ring_nf <;> positivity

end A60.Tail
