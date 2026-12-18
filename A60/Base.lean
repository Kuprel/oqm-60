import A60.Even

open A60.PathWalk

/-! The paths with empty or one-element bands and the odd prime boundary cases. -/

noncomputable section
namespace A60.Base
open Words Finset Multiplier Checks
variable {m N : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

theorem tiny_free (hm : m ≤ 1) (hf : ∀ i, (w i).freq ≠ 0) (l : ℕ) : FreeFour w l := by
  intro v _ _ hz
  ext i
  unfold freq at hz
  rw [sum_eq_single_of_mem i (mem_univ _)] at hz
  · have h := (mul_eq_zero.mp hz).resolve_right (hf i)
    exact_mod_cast h
  · intro j _ hj
    exact (hj (Fin.ext (by omega))).elim

theorem small_odd_cost (u : ℚ) (hm : m ≤ 1) :
    (∑ p : Test m 0, 2*|requested u 0 0 p|) = 0 := by
  interval_cases m <;> simp [Test,requested]

theorem small_even_cost (u s : ℚ) (hm : m ≤ 1) :
    (∑ p : Test m 1, 2*|requested u u (s*u) p|) = 2*m*(|u|+|s*u|) := by
  interval_cases m <;> simp [Test,Fintype.sum_sigma,Fin.sum_univ_two,requested]
  ring

theorem pos_mode (i : Fin N) (hi : 2*i.val+1 < N) : eigenvalue i ≠ 0 := by
  have hc : (2:ℝ)*(i.val:ℝ)+1 < N := by exact_mod_cast hi
  apply ne_of_gt
  rw [eigenvalue]
  refine mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo ⟨?_,?_⟩)
  · have h : 0 < ((i.val:ℝ)+1)*Real.pi/((N:ℝ)+1) := by positivity
    linarith [Real.pi_pos]
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right hc Real.pi_pos]

theorem tiny_group {p : ℕ} (hN : N%2 = 1) (hp : p ≤ 1) (hm : count N p ≤ 1)
    (s : ℚ) (hc : 2*(count N p:ℚ)*(|goal N| + |s*goal N|) < 1) :
    Group N p hN hp s := by
  have hf (i : Fin (count N p)) : (evenList N p hN hp i).freq ≠ 0 := by
    have hi := i.isLt
    unfold count at hi
    unfold evenList Tone.mode
    apply pos_mode
    dsimp
    omega
  refine ⟨1,0,1,by decide,le_rfl,?_⟩
  rw [evenWeight,if_pos (by omega)]
  apply (tiny_free hm hf 1).checks (by decide) _ _ _ (by decide)
  simp only [constant,asRecipe, Recipe.scale,zero_mul,one_mul,zero_sub,abs_neg,zero_add,
    small_even_cost _ _ hm]
  exact hc

end A60.Base
end

noncomputable section
namespace A60.Base
open Words Finset Multiplier Checks
variable {m N : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

theorem prime_lines {p : ℕ} (hp : Nat.Prime p) : Grid.Lines p 1 := by
  refine Grid.lines_rule hp (by decide) ?_
  intro l hl hd
  exact (hl.ne_one (Nat.eq_one_of_dvd_one hd)).elim

theorem prime_odd {N : ℕ} (he : N%2 = 0) (hp : Nat.Prime (N+1)) :
    OddSparse (oddList N) := by
  intro v hw _ hz
  have hl := Triples.periodic_odd he (by omega : N+1 = (N+1)*1) (prime_lines hp) v hw hz
  ext i
  have h := hl (i.val+1) (by omega) 0 (by omega) (by unfold Nat.ModEq; omega)
  rw [mirror_first,show mirror v 0 = 0 by simp [mirror]] at h
  exact h

theorem prime_valid (he : N%2 = 0) (hp : Nat.Prime (N+1)) : Valid N := by
  have h33 : N ≠ 32 := by rintro rfl; norm_num at hp
  by_cases hN : 4 ≤ N
  · exact odd_sparse_valid he hN h33 (prime_odd he hp)
  have hm : N/2 ≤ 1 := by omega
  rw [Valid,dif_neg (by omega)]
  refine ⟨1,?_⟩
  rw [oddWeight,if_pos (by omega)]
  apply (prime_odd he hp).four.checks (by decide) _ _ _ (by decide)
  simp only [constant,asRecipe, Recipe.scale,zero_mul,one_mul,zero_sub,abs_neg,zero_add,
    small_odd_cost _ hm]
  decide

theorem seven_sites : Valid 7 := by
  have hf := EvenCase.no357_of_coprime (by decide : Nat.Coprime (7+1) 105)
  rw [Valid,dif_pos (by decide)]
  refine ⟨EvenCase.group _ _ hf (by decide) _ (Or.inl rfl),
    tiny_group _ _ (by decide) _ ?_⟩
  norm_num [count,goal]

theorem three_sites : Valid 3 := by
  rw [Valid,dif_pos (by decide)]
  exact ⟨tiny_group _ _ (by decide) _ (by norm_num [count,goal]),
    tiny_group _ _ (by decide) _ (by norm_num [count,goal])⟩

theorem five_sites : Valid 5 := by
  rw [Valid,dif_pos (by decide)]
  exact ⟨tiny_group _ _ (by decide) _ (by norm_num [count,goal]),
    tiny_group _ _ (by decide) _ (by norm_num [count,goal])⟩

theorem first_seven (hn : 2 ≤ N) (ht : N ≤ 8) : Valid N := by
  interval_cases N
  · exact prime_valid (by decide) (by decide)
  · exact three_sites
  · exact prime_valid (by decide) (by decide)
  · exact five_sites
  · exact prime_valid (by decide) (by decide)
  · exact seven_sites
  · apply Triples.triples_valid (t := 1) rfl (by decide)
    intro p hp hd
    exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd)

theorem coprime_valid (hn : 2 ≤ N) (hc : (N+1).Coprime 105) : Valid N := by
  rcases le_or_gt 9 N with h|h
  · exact EvenCase.coprime_105_valid h hc
  exact first_seven hn (by omega)

end A60.Base
end

noncomputable section
namespace A60.Base
open Words Finset Multiplier Checks
variable {m N : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

open EvenCase Polynomial

theorem signed_prime {k : ℕ} {z : ℂ} (hk : Nat.Prime k) (ho : _root_.Odd k)
    (hz : IsPrimitiveRoot z (2*k)) (a : ℕ → ℤ) (hw : Grid.weight k a ≤ 20)
    (he : aeval z (Grid.row k a) = 0) (hi : ∃ i, i < k ∧ a i = 0) : ∀ j, j < k → a j = 0 := by
  let b (i : ℕ) := (-1:ℤ)^i * a i
  have hb : Grid.weight k b = Grid.weight k a := by simp [Grid.weight,b,Int.natAbs_mul]
  have he' : aeval (-z) (Grid.row k b) = 0 := by
    rw [← he,Grid.row_value,Grid.row_value]
    apply sum_congr rfl
    intro i _
    simp only [b,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
    rw [mul_comm ((-1:ℂ)^i),mul_assoc,← mul_pow,neg_mul_neg,one_mul]
  have h : Grid.Periodic k 1 b := by
    have hn := Grid.neg_primitive ho hz
    apply prime_lines hk (z := -z)
    · rwa [mul_one]
    · rwa [mul_one,hb]
    · rwa [mul_one]
  obtain ⟨i,hi,hi'⟩ := hi
  intro j hj
  have h0 := h j (by omega) i (by omega) (by unfold Nat.ModEq;omega)
  simpa [b,hi'] using h0

theorem twice_prime_sparse {p k : ℕ} (hk : Nat.Prime k) (ho : _root_.Odd k) (hn : N+1 = 2*k)
    (hN : N%2 = 1) (hp : p ≤ 1) : Sparse (evenList N p hN hp) := by
  intro v hw he
  have hn' : (N+1)/2 = k := by omega
  have hc : 2*count N p ≤ k-p := by dsimp [count];omega
  have hw' := skew_weight hc (Nat.sub_le _ _) v
  have hz : IsPrimitiveRoot (zeta N ^ 2) (2*k) := (primitive_zeta N).pow (by omega) (by omega)
  have h0 := band_eval hN hp v
  rw [he,Complex.ofReal_zero,eq_comm,mul_eq_zero,hn'] at h0
  have nz : zeta N ^ (p+1) ≠ 0 := pow_ne_zero _ ((primitive_zeta N).ne_zero (by omega))
  have hu : ∃ i, i < k ∧ skew (k-p) v i = 0 := by
    obtain ⟨r,hr⟩ := ho
    by_cases h : p = 0
    · exact ⟨r,by omega,by rw [skew,dif_neg (by omega),dif_neg (by omega)]⟩
    · exact ⟨k-1,by omega,by rw [skew,dif_neg (by omega),dif_neg (by omega)]⟩
  have hh := signed_prime hk ho hz (skew (k-p) v) (by omega) (h0.resolve_left nz) hu
  ext i
  simpa [skew,i.isLt] using hh i.val (by omega)

theorem twice_prime_valid {k : ℕ} (hk : Nat.Prime k) (hn : N+1 = 2*k) : Valid N := by
  by_cases hsmall : N ≤ 8
  · exact first_seven (by have := hk.two_le;omega) hsmall
  have ho : _root_.Odd k := hk.odd_of_ne_two (by omega)
  have he : N%2 = 1 := by omega
  have hgroup {p : ℕ} (hp : p ≤ 1) (s : ℚ) (hs : s = 0 ∨ s = 1) : Group N p he hp s := by
    have hm : 2 ≤ count N p := by unfold count;omega
    have h := twice_prime_sparse hk ho hn he hp
    have ha := (margin (count N p) s (by exact_mod_cast hm) hs).2.1
    refine ⟨2,adjust (count N p) s,N*scaleD (count N p) s,by decide,ha,?_⟩
    rw [evenWeight,if_neg (by omega)]
    exact h.checks hm (by unfold count;omega) s hs
  rw [Valid,dif_pos he]
  exact ⟨hgroup _ _ (Or.inl rfl),hgroup _ _ (Or.inr rfl)⟩

end A60.Base
end

noncomputable section
namespace A60.Base
open Words Finset Multiplier Checks
variable {m N : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

theorem through_eighteen (h : Admissible (N+1)) (hn : N ≤ 18) : Valid N := by
  obtain ⟨h2,h6,h15,_⟩ := h
  by_cases h8 : N ≤ 8
  · exact first_seven (by omega) h8
  by_cases h9 : N = 9
  · subst N;exact twice_prime_valid (k := 5) (by decide) rfl
  by_cases h13 : N = 13
  · subst N;exact twice_prime_valid (k := 7) (by decide) rfl
  apply coprime_valid (by omega)
  interval_cases N <;> first | decide | omega

theorem no_collision_small (hn : 2 ≤ N) (ht : N ≤ 18) (h : NoCollision N) :
    SmallLaw N := (uniform_of_valid (through_eighteen (h.admissible hn) ht)).compress

theorem coprime_law (hn : 2 ≤ N) (hc : (N+1).Coprime 105) : SmallLaw N :=
  (uniform_of_valid (coprime_valid hn hc)).compress

end A60.Base
end
