import A60.Phases

/-! One coordinate for each positive frequency, sum, or unordered difference. -/
noncomputable section
namespace A60.FourPrime
open Set
variable {p : ℕ}

abbrev Coord (p : ℕ) := (Mode p × Mode p) ⊕ Mode p

def gap : Coord p → ℝ
  | .inl (i,j) => if i < j then freq p i - freq p j else freq p i + freq p j
  | .inr i => freq p i

def desired : Coord p → ℝ
  | .inl (i,j) => if i.val % 2 = j.val % 2 then -(1 / (4*(p:ℝ)-1)) else 0
  | .inr i => if i.val % 2 = 0 then 0 else -(1 / (4*(p:ℝ)-1))

def charAt (z : Mode p → Circle) : Coord p → Circle
  | .inl (i,j) => if i < j then z i / z j else z i * z j
  | .inr i => z i

def moment (z : Mode p → Circle) (j : Coord p) : ℝ := (charAt z j : ℂ).re

def orbit (p : ℕ) (t : ℝ) (i : Mode p) := Circle.exp (freq p i * t)

lemma char_mul (z w : Mode p → Circle) (j : Coord p) :
    charAt (z*w) j = charAt z j * charAt w j := by
  rcases j with ⟨i,j⟩|i
  · simp only [charAt,Pi.mul_apply]
    split
    · exact mul_div_mul_comm _ _ _ _
    · exact mul_mul_mul_comm _ _ _ _
  · rfl

lemma char_time (t : ℝ) (j : Coord p) :
    charAt (orbit p t) j = Circle.exp (gap j * t) := by
  rcases j with ⟨i,j⟩|i
  · simp only [charAt,gap,orbit]
    split <;> simp [add_mul,sub_mul,Circle.exp_add,Circle.exp_sub]
  · rfl

lemma moment_time (t : ℝ) (j : Coord p) :
    moment (orbit p t) j = Real.cos (gap j * t) := by
  rw [moment, char_time, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

lemma moment_continuous (p : ℕ) : Continuous (moment (p := p)) := by
  apply continuous_pi
  rintro (⟨i,j⟩|i)
  · simp only [moment,charAt]
    split
    · simp only [div_eq_mul_inv,Circle.coe_mul,Circle.coe_inv_eq_conj]
      fun_prop
    · fun_prop
  · simp only [moment,charAt]
    fun_prop

private lemma angle (i : Mode p) : ((i.val:ℝ)+1)*Real.pi/(4*p) ∈ Set.Ioo 0 (Real.pi/2) := by
  have hi := i.isLt
  have hp : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hr : (i.val:ℝ)+1 < 2*p := by exact_mod_cast (by omega : i.val+1 < 2*p)
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  linarith [mul_lt_mul_of_pos_right hr Real.pi_pos]

lemma freq_pos (i : Mode p) : 0 < freq p i := by
  have he := angle i
  exact mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo ⟨by linarith [he.1,Real.pi_pos],he.2⟩)

lemma freq_lt (i j : Mode p) (hij : i < j) : freq p j < freq p i := by
  have hi := angle i
  have hj := angle j
  have hp : (0:ℝ) < p := by have := i.isLt; exact_mod_cast (by omega : 0 < p)
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  refine Real.strictAntiOn_cos ⟨hi.1.le, by linarith [hi.2,Real.pi_pos]⟩
    ⟨hj.1.le, by linarith [hj.2,Real.pi_pos]⟩ ?_
  gcongr
  exact hij

theorem gap_ne (j : Coord p) : gap j ≠ 0 := by
  rcases j with ⟨i,j⟩|i
  · rw [gap]
    split_ifs with hij
    · exact sub_ne_zero.mpr (freq_lt i j hij).ne'
    · exact (add_pos (freq_pos i) (freq_pos j)).ne'
  · exact (freq_pos i).ne'

theorem stretched (ho : Odd p) (hp : 7 ≤ p) (j : Coord p) :
    (law ho hp).E (fun x => (charAt (phase x) j : ℂ)) =
      ((delta p * (4*(p:ℝ)-1)) * desired j : ℝ) := by
  have hn : 4*(p:ℝ)-1 ≠ 0 := by have h : (7:ℝ) ≤ p := by exact_mod_cast hp
                                linarith
  have hd : delta p * (4*(p:ℝ)-1) * -(1/(4*(p:ℝ)-1)) = -delta p := by field_simp
  rcases j with ⟨i,j⟩|i
  · simp only [desired,charAt]
    by_cases hij : i < j
    · simp only [if_pos hij]
      have hh := phase_cross ho hp i j true false hij.ne
      by_cases he : i.val % 2 = j.val % 2
      · rw [if_pos he,hd,Complex.ofReal_neg]
        simp only [div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]
        exact hh.trans (if_pos he)
      · rw [if_neg he,mul_zero,Complex.ofReal_zero]
        simp only [div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]
        exact hh.trans (if_neg he)
    · simp only [if_neg hij,Circle.coe_mul]
      by_cases he : i.val % 2 = j.val % 2
      · rw [if_pos he,hd,Complex.ofReal_neg]
        by_cases h : i = j
        · subst j
          exact phase_diag ho hp i true
        exact (phase_cross ho hp i j true true h).trans (if_pos he)
      · rw [if_neg he,mul_zero,Complex.ofReal_zero]
        exact (phase_cross ho hp i j true true (by intro h; apply he; rw [h])).trans (if_neg he)
  · simp only [desired,charAt]
    change (law ho hp).E (fun x => turn true (val x i)) = _
    rw [phase_mean]
    split
    · rw [mul_zero,Complex.ofReal_zero]
    · rw [hd,Complex.ofReal_neg]

end A60.FourPrime
