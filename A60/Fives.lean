import A60.Base

/-! Five-line relations. A short relation has multiplicities divisible by five
    for every joint pattern. This gives a local uniqueness bound at each test. -/

noncomputable section
namespace A60.Fives
open Words Words.Table Finset Multiplier
variable {m N k : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

theorem periodic_sum {a : ℕ → ℤ} (hp : Grid.Periodic 5 k a) :
    (∑ i ∈ range (5*k), a i) = 5*∑ i ∈ range k, a i := by
  suffices hs : ∀ b : ℕ, b ≤ 5 → (∑ i ∈ range (b*k), a i) = b*∑ i ∈ range k, a i by
    simpa using hs 5 le_rfl
  intro b hb
  induction b with
  | zero => simp
  | succ b ih =>
    have hl : (b+1)*k ≤ 5*k := Nat.mul_le_mul_right _ hb
    rw [Nat.succ_mul, sum_range_add,ih (by omega),Nat.cast_succ,add_mul,one_mul]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    exact hp (b*k+j) (by rw [Nat.succ_mul] at hl;omega) j
      (by rw [Nat.succ_mul] at hl;omega) (by simp [Nat.ModEq])

def Blocks (w : Fin m → Tone N S) : Prop :=
  ∀ v u, weight v ≤ 10 → weight u ≤ 10 → freq w v = 0 → freq w u = 0 →
    ∀ f : ℤ → ℤ → ℤ, f 0 0 = 0 → 5 ∣ ∑ i, f (v i) (u i)

theorem path_blocks (he : N%2 = 0) (hn : N+1 = 5*k) (hf : Grid.Isolated 5 k) :
    Blocks (Checks.oddList N) := by
  intro v u hv hu hv0 hu0 f h0
  have hl : Grid.Lines 5 k := Grid.lines_rule (by decide) (by omega) hf
  have hp := Triples.periodic_odd he hn hl v hv hv0
  have hq := Triples.periodic_odd he hn hl u hu hu0
  let a := fun i => f (mirror v i) (mirror u i)
  have ha : Grid.Periodic 5 k a := by
    intro i hi j hj hij
    dsimp [a]
    rw [hp _ hi _ hj hij,hq _ hi _ hj hij]
  have hs := periodic_sum ha
  rw [show 5*k = 2*(N/2)+1 by omega, sum_odd_range] at hs
  simp only [a,mirror_first,mirror_last,show mirror v 0 = 0 by simp [mirror],
    show mirror u 0 = 0 by simp [mirror],h0,zero_add,sum_add_distrib] at hs
  omega

theorem Blocks.charge_dvd (h : Blocks w) {v : V (Fin m)}
    (hw : weight v ≤ 10) (hz : freq w v = 0) : 5 ∣ charge v :=
  h v v hw hw hz hz (fun x _ => x) rfl

theorem Blocks.weight_dvd (h : Blocks w) {v : V (Fin m)}
    (hw : weight v ≤ 10) (hz : freq w v = 0) : 5 ∣ (weight v:ℤ) := by
  rw [weight,Nat.cast_sum]
  exact h v v hw hw hz hz (fun x _ => x.natAbs) (by simp)

theorem Blocks.four (h : Blocks w) : FreeFour w 0 := by
  intro v hv _ hz
  have := h.weight_dvd (by omega) hz
  exact weight_eq_zero.mp (by omega)

end A60.Fives
end

noncomputable section
namespace A60.Fives
open Words Words.Table Finset Multiplier
variable {m N k : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

theorem Blocks.lower (h : Blocks w) {v u : V (Fin m)}
    (hv : weight v ≤ 10) (hu : weight u ≤ 10) (hv0 : freq w v = 0) (hu0 : freq w u = 0)
    (f : ℤ → ℤ → ℤ) (h0 : f 0 0 = 0) (hn : ∀ x y, 0 ≤ f x y) (i : Fin m)
    (hi : 0 < f (v i) (u i)) : 5 ≤ ∑ j, f (v j) (u j) := by
  have hd := h v u hv hu hv0 hu0 f h0
  have hp := single_le_sum (f := fun j => f (v j) (u j))
    (fun j _ => hn _ _) (mem_univ i)
  omega

theorem Blocks.bound (h : Blocks w) {v : V (Fin m)}
    (hv : weight v ≤ 10) (hz : freq w v = 0) (hc : charge v = 0) (i : Fin m) :
    (v i).natAbs ≤ 1 := by
  by_contra! hi
  let f := fun x (_ : ℤ) => if x = v i then (1:ℤ) else 0
  have hl := h.lower hv hv hz hz f (by simp [f,Ne.symm (show v i ≠ 0 by omega)])
    (by intros; unfold f;split <;>omega) i (by simp [f])
  have hu : (∑ j, f (v j) (v j)) * 4 ≤ (weight v:ℤ) := by
    rw [weight,Nat.cast_sum,sum_mul]
    by_cases he : 0 < v i
    · rw [← add_zero (∑ j, ((v j).natAbs:ℤ)),← hc,charge,← sum_add_distrib]
      apply sum_le_sum
      intro j _
      unfold f
      split <;> omega
    · rw [← sub_zero (∑ j, ((v j).natAbs:ℤ)),← hc,charge,← sum_sub_distrib]
      apply sum_le_sum
      intro j _
      unfold f
      split <;> omega
  omega

theorem Blocks.unique (h : Blocks w) {v u : V (Fin m)}
    (hv : weight v ≤ 10) (hu : weight u ≤ 10) (hv0 : freq w v = 0) (hu0 : freq w u = 0)
    {a b : Fin m} (hva : v a = 1) (hua : u a = 1) (hvb : v b = -1) (hub : u b = -1) :
    v = u := by
  let f := fun x y : ℤ => if x = 1 ∧ y = 1 then (1:ℤ) else 0
  let g := fun x y : ℤ => if x = -1 ∧ y = -1 then (1:ℤ) else 0
  have hf := h.lower hv hu hv0 hu0 f (by decide) (by intros;unfold f;split <;> omega)
    a (by simp [f,hva,hua])
  have hg := h.lower hv hu hv0 hu0 g (by decide) (by intros;unfold g;split <;> omega)
    b (by simp [g,hvb,hub])
  have hl : (weight (v-u):ℤ) + 2*(∑ i, f (v i) (u i)) + 2*(∑ i, g (v i) (u i)) ≤
      (weight v:ℤ) + weight u := by
    simp only [weight,Nat.cast_sum,mul_sum,← sum_add_distrib,Pi.sub_apply]
    apply sum_le_sum
    intro i _
    unfold f g
    split_ifs <;> omega
  exact sub_eq_zero.mp (weight_eq_zero.mp (by omega))

end A60.Fives
end

noncomputable section
namespace A60.Fives
open Words Words.Table Finset Multiplier
variable {m N k : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

def near (w : Fin m → Tone N S) (v r : V (Fin m)) : Prop :=
  r ≠ 0 ∧ freq w r = 0 ∧ weight r ≤ 10 ∧ weight (v-r) ≤ 8 ∧ charge r = charge v

theorem Blocks.ten (h : Blocks w) {v r : V (Fin m)} (hc : Accept true (charge v))
    (hr : near w v r) : charge r = 0 ∧ weight r = 10 := by
  obtain ⟨hr,hz,hw,_,he⟩ := hr
  have := hc rfl
  have := h.charge_dvd hw hz
  have := h.weight_dvd hw hz
  have := wt_parity r
  have := mt weight_eq_zero.mp hr
  omega

theorem ten_shape {r : V (Fin m)} (hw : weight r = 10) (hu : ∀ i, (r i).natAbs ≤ 1) :
    shape r = M [1,1,1,1,1,1,1,1,1,1] := by
  have h : shape r = weight r • ({1}:Shape) := by
    rw [shape,weight,sum_smul]
    apply sum_congr rfl
    intro i _
    have hi := hu i
    rcases (show (r i).natAbs = 0 ∨ (r i).natAbs = 1 by omega) with h|h <;>
      rw [h] <;> decide +kernel
  rw [h,hw]
  decide +kernel

def shift (x y : ℤ) : Shape :=
  atom (y+1).natAbs + ((atom (x-1).natAbs + (M [1,1,1,1,1,1,1,1,1,1]).erase x.natAbs).erase y.natAbs)

theorem shift_rule (x y : ℤ) (hx : x.natAbs ≤ 1) (hy : y.natAbs ≤ 1)
    (hs : (shift x y).sum ≤ 8) :
    x = 1 ∧ y = -1 ∧ shift x y = M [1,1,1,1,1,1,1,1] := by
  have hx' : -1 ≤ x := by omega
  have hy' : -1 ≤ y := by omega
  have hx'' : x ≤ 1 := by omega
  have hy'' : y ≤ 1 := by omega
  interval_cases x <;> interval_cases y <;> first | decide +kernel | exact absurd hs (by decide +kernel)

theorem Blocks.shifted (h : Blocks w) {a b : Fin m} (hab : a ≠ b)
    {r : V (Fin m)} (hr : near w (unit a-unit b) r) :
    r a = 1 ∧ r b = -1 ∧ shape (unit a-unit b-r) = M [1,1,1,1,1,1,1,1] := by
  obtain ⟨hc,hw⟩ := h.ten (by simp [Accept]) hr
  obtain ⟨_,hz,hw',hd,_⟩ := hr
  have hu := h.bound hw' hz hc
  have he : shape (unit a-unit b-r) = shift (r a) (r b) := by
    rw [← shape_neg, show -(unit a - unit b - r) = r-unit a+unit b by abel,
      shape_plus,shape_minus,ten_shape hw hu,Pi.sub_apply,
      show unit a b = 0 from if_neg hab.symm,sub_zero]
    rfl
  rw [← shape_sum,he] at hd
  rw [he]
  exact shift_rule _ _ (hu a) (hu b) hd

end A60.Fives
end

noncomputable section
namespace A60.Fives
open Words Words.Table Finset Multiplier
variable {m N k : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

theorem read_none (w : Fin m → Tone N S) {v : V (Fin m)} (hv : weight v ≤ 2)
    (hn : ¬∃ r, near w v r) : oddOp (kernel w) v = oddOp delta v := by
  apply odd_local
  intro z hz hc
  have h : freq w (v+z) = 0 ↔ v+z = 0 := by
    refine ⟨fun h => ?_, fun h => by rw [h,freq_zero]⟩
    by_contra hne
    exact hn ⟨v+z,hne,h,(weight_add _ _).trans (by omega),by simpa using hz,
      by rw [charge_add,hc rfl,add_zero]⟩
  simp only [kernel,delta,h]

theorem read_single (w : Fin m → Tone N S) {v r : V (Fin m)} (hv : weight v ≤ 2)
    (hr : near w v r) (hu : ∀ u, near w v u → u = r) :
    oddOp (kernel w) v = oddOp delta v + oddOp delta (v-r) := by
  have he : oddOp (kernel w) v = oddOp (delta + (fun x => delta (x-r))) v := by
    apply odd_local
    intro z hz hc
    have h : freq w (v+z) = 0 ↔ v+z = 0 ∨ v+z = r := by
      constructor
      · intro h
        by_cases hne : v+z = 0
        · exact Or.inl hne
        exact Or.inr (hu (v+z) ⟨hne,h,(weight_add _ _).trans (by omega),by simpa using hz,
          by rw [charge_add,hc rfl,add_zero]⟩)
      · rintro (h|h)
        · rw [h,freq_zero]
        · rw [h];exact hr.2.1
    simp only [kernel,delta,Pi.add_apply,sub_eq_zero,h]
    by_cases h0 : v+z = 0
    · simp [h0,Ne.symm hr.1]
    · simp [h0]
  rw [he,map_add,Pi.add_apply,odd_local.translate]

theorem Blocks.mass (h : Blocks w) : (oddSeed w).asRecipe.coeff 0 = oddMass m := by
  have hn : ¬∃ r, near w 0 r := by
    rintro ⟨r,hr⟩
    have := (h.ten (by simp [Accept]) hr).2
    have hw := hr.2.2.2.1
    simp [this] at hw
  have he := odd_read w (Tone.zero N S) 0 (Or.inl (by simp [Tone.zero]))
  simp only [Tone.zero,read_none w (by simp : weight (0:V (Fin m)) ≤ 2) hn,odd_value,
    charge_zero,if_true,shape_zero,Fintype.card_fin] at he
  rw [he]
  exact odd_nil _

theorem Blocks.single (h : Blocks w) (p : Test m 0) (r : V (Fin m)) (hr : near w (testVec p) r) :
    (∀ u, near w (testVec p) u → u = r) ∧ oddOp delta (testVec p-r) = 576 := by
  obtain ⟨hc,_⟩ := h.ten (odd_test p).1 hr
  have hc' := hr.2.2.2.2
  rw [odd_value,charge_sub,hc',sub_self,if_pos rfl]
  have hv : charge (testVec p) = 0 := hc'.symm.trans hc
  unfold testVec at hv hr ⊢
  split_ifs at hv hr ⊢ with ha hb
  · have hab : p.1 ≠ (⟨p.2.val,by omega⟩ : Fin m) := Fin.ne_of_val_ne (by dsimp;omega)
    obtain ⟨hr1,hr2,hs⟩ := h.shifted hab hr
    constructor
    · intro u hu
      obtain ⟨hu1,hu2,_⟩ := h.shifted hab hu
      exact h.unique hu.2.2.1 hr.2.2.1 hu.2.1 hr.2.1 hu1 hr1 hu2 hr2
    · rw [hs,odd_11111111]
  · simp at hv
  · simp at hv

end A60.Fives
end

noncomputable section
namespace A60.Fives
open Words Words.Table Finset Multiplier
variable {m N k : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

theorem ideal (hn : 0 < N) (p : Test m 0) :
    oddOp delta (testVec p) = N*oddScale m * requested (Checks.goal N) 0 0 p := by
  have hN : (N:ℚ) ≠ 0 := by positivity
  obtain ⟨_,hs,he⟩ := odd_test p
  rw [odd_value,Fintype.card_fin,he]
  split
  · rw [hs (by assumption),odd_11,oddScale,Checks.goal]
    field_simp
    ring
  · simp

theorem Blocks.error (h : Blocks w) (hn : 0 < N) (p : Test m 0) :
    2 * |(oddSeed w).asRecipe.coeff (request w p).packet -
      N*oddScale m * requested (Checks.goal N) 0 0 p| ≤ 1152 := by
  have hv := (test_size p).1
  rw [odd_read w _ _ (Or.inl (freq_test w p).symm),← ideal hn]
  by_cases he : ∃ r, near w (testVec p) r
  · obtain ⟨r,hr⟩ := he
    obtain ⟨hu,hc⟩ := h.single p r hr
    rw [read_single w hv hr hu,hc,add_sub_cancel_left]
    norm_num
  · rw [read_none w hv he,sub_self,abs_zero]
    norm_num

theorem margin (n : ℚ) (hn : 8 ≤ n) :
    oddMass n + n^2*1152 < 2*n*oddScale n := by
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hn
  unfold oddMass oddScale
  apply sub_pos.mp
  ring_nf
  positivity

theorem Blocks.checks (h : Blocks w) (hm : 8 ≤ m) (hn : N = 2*m) :
    RationalChecks (request w : Test m 0 → _) (requested (Checks.goal N) 0 0)
      (oddSeed w).asRecipe (N*oddScale m) := by
  have hN : 0 < N := by omega
  have hp := (odd_margin (m:ℚ) (by exact_mod_cast (by omega : 2 ≤ m))).1
  refine h.four.checks (by decide) _ _ _ (mul_pos (by positivity) hp) ?_
  rw [h.mass]
  apply lt_of_le_of_lt (add_le_add le_rfl (sum_le_sum fun p _ => h.error hN p))
  rw [sum_const,card_univ,count_tests,nsmul_eq_mul,hn]
  simpa using margin m (by exact_mod_cast hm)

theorem five_valid (hn : N+1 = 5*k) (he : N%2 = 0) (hf : Grid.Isolated 5 k) :
    Checks.Valid N := by
  by_cases h1 : k = 1
  · apply Base.prime_valid he
    rw [hn,h1];decide
  have h2 : k ≠ 3 := by
    rintro rfl
    have := hf 3 (by decide) (by decide);omega
  have hm : 8 ≤ N/2 := by omega
  rw [Checks.Valid,dif_neg (by omega)]
  unfold Checks.Odd Checks.oddWeight
  rw [if_neg (by omega),dif_neg (by omega)]
  exact ⟨_,(path_blocks he hn hf).checks hm (by omega)⟩

theorem five_law (hn : N+1 = 5*k) (he : N%2 = 0) (hf : Grid.Isolated 5 k) :
    SmallLaw N := (Checks.uniform_of_valid (five_valid hn he hf)).compress

theorem path24 : SmallLaw 24 := by
  apply five_law (k := 5) rfl (by decide)
  intro p hp hd
  exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd)

end A60.Fives
end
