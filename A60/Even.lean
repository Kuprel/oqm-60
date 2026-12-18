import A60.Lines

open A60.PathWalk

/-! Exact double-step corrections and the unrestricted signed walk on each even band. -/

noncomputable section
namespace A60.EvenCase
open Words Words.Table Finset Multiplier
variable {m N : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

def twice (v : V (Fin m)) := v+v

theorem double_apply (g : ℚ) (f : F (Fin m)) (v : V (Fin m)) :
    doubles g f (twice v) = -(step (-g) (fun u => f (twice u)) v) := by
  rw [step_apply]
  simp only [doubles,LinearMap.coe_mk, AddHom.coe_mk,twice,
    show ∀ i, v+unit i+(v+unit i) = v+v+(unit i+unit i) by intro i; abel,
    show ∀ i, v-unit i+(v-unit i) = v+v-(unit i+unit i) by intro i; abel]
  ring

theorem double_value (g A : ℚ) (v : V (Fin m)) :
    correction g A delta (twice v) = A/(2*g)*walks m (-g) 2 (shape v) := by
  have he : (fun u : V (Fin m) => delta (twice u)) = delta := by
    ext u
    have h : twice u = 0 ↔ u = 0 := by
      constructor
      · intro hz
        ext i
        have := congrFun hz i
        simp only [twice,Pi.add_apply,Pi.zero_apply] at *
        omega
      · rintro rfl; simp [twice]
    simp [delta,h]
  have hf : (fun u : V (Fin m) => doubles g delta (twice u)) = -step (-g) delta := by
    ext u
    rw [double_apply,he]
    rfl
  rw [correction,pow_two]
  change A/(2*g)*(doubles g (doubles g delta) (twice v)) = _
  rw [double_apply,hf,map_neg,Pi.neg_apply,neg_neg]
  have h := step_walks (-g) 2 v
  rw [Fintype.card_fin,pow_two] at h
  exact congrArg (A/(2*g) * ·) h

def unpaired (v : V (Fin m)) := ∃ i, v i % 2 = 1

theorem shifted_unpaired {v : V (Fin m)} (h : unpaired v) (i : Fin m) :
    unpaired (v+(unit i+unit i)) ∧ unpaired (v-(unit i+unit i)) := by
  obtain ⟨j,hj⟩ := h
  exact ⟨⟨j,by simp only [Pi.add_apply];omega⟩,⟨j,by simp only [Pi.add_apply,Pi.sub_apply];omega⟩⟩

theorem double_zero {f : F (Fin m)} (hf : ∀ v, unpaired v → f v = 0) (g : ℚ) :
    ∀ v, unpaired v → doubles g f v = 0 := by
  intro v hv
  simp only [doubles,LinearMap.coe_mk,AddHom.coe_mk,hf v hv,mul_zero]
  rw [sum_eq_zero,sub_zero]
  intro i _
  rw [hf _ (shifted_unpaired hv i).1,hf _ (shifted_unpaired hv i).2,add_zero]

theorem correction_zero (g A : ℚ) (v : V (Fin m)) (h : unpaired v) :
    correction g A delta v = 0 := by
  have hz : ∀ u : V (Fin m), unpaired u → delta u = 0 := by
    rintro u ⟨i,hi⟩
    exact if_neg (by rintro rfl; simp at hi)
  rw [correction,pow_two]
  change A/(2*g)*doubles g (doubles g delta) v = 0
  rw [double_zero (double_zero hz g) g v h,mul_zero]

end A60.EvenCase
end

noncomputable section
namespace A60.EvenCase
open Words Words.Table Finset Multiplier
variable {m N : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

def scaleD (n s : ℚ) := -evenValue n s (M [1,1])
def adjust (n s : ℚ) := evenValue n s (M [2]) + scaleD n s
def massF (n s g : ℚ) := evenValue n s (M []) + adjust n s / (2*g) * (2*n+g^2)
def err (n s : ℚ) := evenValue n s (M [1]) + s*scaleD n s

theorem e0_nil (n : ℚ) : evenValue n 0 (M []) =
    15888*n^4-1584*n^3+1260*n^2-2310*n := by
  rw [evenValue,w8_nil,w6_nil,w4_nil,w2_nil,w0_nil]
  ring

theorem e0_11 (n : ℚ) : evenValue n 0 (M [1,1]) =
    -4864*n^3-6336*n^2+14560*n-31920 := by
  rw [evenValue,w8_11,w6_11,w4_11,w2_11,cutoff n 0 0 (M [1,1]) (by decide +kernel)]
  ring

theorem e0_2 (n : ℚ) : evenValue n 0 (M [2]) =
    -2432*n^3-2112*n^2+5600*n-6384 := by
  rw [evenValue,w8_2,w6_2,w4_2,w2_2,cutoff n 0 0 (M [2]) (by decide +kernel)]
  ring

theorem e0_1 (n : ℚ) : evenValue n 0 (M [1]) =
    0 := by
  rw [evenValue,w8_1,w6_1,w4_1,w2_1,cutoff n 0 0 (M [1]) (by decide +kernel)]
  ring

theorem e1_nil (n : ℚ) : evenValue n 1 (M []) =
    15888*n^4-4016*n^3+1524*n^2-490*n+1 := by
  rw [evenValue,w8_nil,w6_nil,w4_nil,w2_nil,w0_nil]
  ring

theorem e1_11 (n : ℚ) : evenValue n 1 (M [1,1]) =
    -4864*n^3-3168*n^2+9520*n-15064 := by
  rw [evenValue,w8_11,w6_11,w4_11,w2_11,cutoff n 1 0 (M [1,1]) (by decide +kernel)]
  ring

theorem e1_2 (n : ℚ) : evenValue n 1 (M [2]) =
    -2432*n^3-528*n^2+3080*n-2296 := by
  rw [evenValue,w8_2,w6_2,w4_2,w2_2,cutoff n 1 0 (M [2]) (by decide +kernel)]
  ring

theorem e1_1 (n : ℚ) : evenValue n 1 (M [1]) =
    -4864*n^3-2112*n^2+7840*n-7160 := by
  rw [evenValue,w8_1,w6_1,w4_1,w2_1,cutoff n 1 0 (M [1]) (by decide +kernel)]
  ring

theorem margin (n s : ℚ) (hn : 2 ≤ n) (hs : s = 0 ∨ s = 1) :
    0 < scaleD n s ∧ 0 ≤ adjust n s ∧
    massF n s 2 + 2*n*|err n s| < (4*n-1)*scaleD n s := by
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hn
  have he : 0 ≤ err (2+x) s := by
    rcases hs with rfl|rfl <;>
      simp only [err,scaleD,e0_1,e1_1,e0_11,e1_11] <;> ring_nf <;> positivity
  rw [abs_of_nonneg he]
  rcases hs with rfl|rfl <;>
    simp only [massF,adjust,err,scaleD,e0_nil,e1_nil,e0_1,e1_1,e0_11,e1_11,e0_2,e1_2] <;>
    refine ⟨?_,?_,sub_pos.mp ?_⟩ <;> ring_nf <;> positivity

end A60.EvenCase
end

noncomputable section
namespace A60.EvenCase
open Words Words.Table Finset Multiplier
variable {m N : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

def base (s g : ℚ) (v : V (Fin m)) :=
  (evenOp s + correction g (adjust m s) : Words.Op (Fin m)) delta v

theorem base_mass (s g : ℚ) : base s g (0 : V (Fin m)) = massF m s g := by
  have h := double_value g (adjust m s) (0 : V (Fin m))
  rw [show twice (0 : V (Fin m)) = 0 by simp [twice],shape_zero,show (0:Shape) = M [] by rfl,
    w2_nil,neg_sq] at h
  unfold base
  rw [LinearMap.add_apply, Pi.add_apply, even_value, h, shape_zero,Fintype.card_fin]
  rfl

theorem base_diff (s g : ℚ) {i j : Fin m} (h : i ≠ j) :
    base s g (unit i-unit j) = -scaleD m s := by
  have hu : unpaired (unit i-unit j) := ⟨i,by simp [unit,h]⟩
  unfold base
  rw [LinearMap.add_apply,Pi.add_apply,even_value,correction_zero _ _ _ hu,
    shape_diff h,Fintype.card_fin,add_zero,scaleD,neg_neg]

theorem base_plus (s g : ℚ) (hg : 0 < g) (i j : Fin m) :
    base s g (unit i+unit j) = -scaleD m s := by
  unfold base
  rw [LinearMap.add_apply,Pi.add_apply,even_value,Fintype.card_fin]
  by_cases h : i = j
  · subst j
    have he := double_value g (adjust m s) (unit i)
    rw [unit_profile,show ({1}:Shape) = M [1] by rfl,w2_1] at he
    rw [shape_double,show unit i + unit i = twice (unit i) by rfl,he, adjust]
    field_simp
    ring
  · have hu : unpaired (unit i+unit j) := ⟨i,by simp [unit,h]⟩
    rw [correction_zero _ _ _ hu,shape_pair h,add_zero,scaleD,neg_neg]

theorem base_one (s g : ℚ) (i : Fin m) :
    base s g (unit i) = evenValue m s (M [1]) := by
  have hu : unpaired (unit i) := ⟨i,by simp [unit]⟩
  unfold base
  rw [LinearMap.add_apply,Pi.add_apply,even_value,correction_zero _ _ _ hu,
    unit_profile,Fintype.card_fin,add_zero]
  rfl

theorem base_test (s g : ℚ) (hg : 0 < g) (hN : 0 < N) (p : Test m 1) :
    base s g (testVec p) - (N:ℚ)*scaleD m s *
      requested (Checks.goal N) (Checks.goal N) (s * Checks.goal N) p =
    if p.2.val = 2*p.1.val+1 then err m s else 0 := by
  have hpos : (N:ℚ) ≠ 0 := by positivity
  unfold testVec requested Checks.goal err
  split_ifs with h h' h'' <;> try omega
  · rw [base_diff s g (Fin.ne_of_val_ne (by dsimp; omega))]
    field_simp
    ring
  · rw [base_plus _ _ hg]
    field_simp
    ring
  · rw [base_one]
    field_simp
    ring

end A60.EvenCase
end

noncomputable section
namespace A60.EvenCase
open Words Words.Table Finset Multiplier
variable {m N : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

theorem base_cost (s g : ℚ) (hg : 0 < g) (hN : 0 < N) :
    (∑ p : Test m 1, 2 * |base s g (testVec p) - (N:ℚ)*scaleD m s *
      requested (Checks.goal N) (Checks.goal N) (s * Checks.goal N) p|) =
      2*m*|err m s| := by
  rw [Fintype.sum_sigma]
  have he (i : Fin m) :
      (∑ j : Fin (2*i.val+1+1), 2*|if j.val = 2*i.val+1 then err m s else 0|) =
        2*|err m s| := by
    rw [sum_eq_single_of_mem (Fin.last (2*i.val+1)) (mem_univ _)]
    · simp
    · intro j _ hj
      have h : j.val ≠ 2*i.val+1 := by intro h; exact hj (Fin.ext h)
      simp [h]
  simp only [base_test _ _ hg hN,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

def Sparse (w : Fin m → Tone N S) : Prop :=
  ∀ v, weight v ≤ 10 → freq w v = 0 → v = 0

theorem Sparse.covers (h : Sparse w) : Covers w {0} false := by
  intro v hv _
  rw [mem_singleton]
  exact ⟨by rintro rfl; simp,h v hv⟩

theorem Sparse.four (h : Sparse w) : FreeFour w 1 :=
  fun v hv _ => h v (by omega)

theorem Sparse.coeff (h : Sparse w) (s g : ℚ) (a : Tone N S) (v : V (Fin m))
    (ha : a.freq = freq w v) (hv : weight v ≤ 2) :
    (evenSeed w s g (adjust m s)).asRecipe.coeff a.packet = base s g v := by
  rw [h.covers.even _ _ _ a v ha hv,sum_singleton,sub_zero]
  rfl

end A60.EvenCase
end

noncomputable section
namespace A60.Grid
open Polynomial Finset
variable {p m k : ℕ} {z : ℂ}

def SkewRule (m : ℕ) : Prop :=
  ∀ {z : ℂ}, IsPrimitiveRoot z (2*m) → ∀ a, weight m a ≤ 20 →
    aeval z (row m a) = 0 →
      weight m a = 0 ∨ (11 ≤ weight m a ∧ Odd (weight m a))

theorem neg_primitive (hm : Odd m) (hz : IsPrimitiveRoot z (2*m)) :
    IsPrimitiveRoot (-z) m := by
  have hp := hm.pos
  have h₂ : IsPrimitiveRoot (z^m) 2 := hz.pow (by omega) (mul_comm 2 m)
  have h := h₂.geom_sum_eq_zero (by decide)
  rw [show 2 = 1+1 by decide,sum_range_succ,sum_range_one,pow_zero,pow_one] at h
  refine ⟨?_,?_⟩
  · rw [hm.neg_pow]
    linear_combination -h
  intro b hb
  have h₁ : IsPrimitiveRoot (z^2) m := hz.pow (by omega) rfl
  apply h₁.dvd_of_pow_eq_one
  rw [← neg_sq z,← pow_mul,mul_comm, pow_mul,hb,one_pow]

theorem skew_odd (hm : Odd m) (hl : LargeRule m 11) : SkewRule m := by
  intro z hz a hw he
  let b (i : ℕ) := (-1:ℤ)^i * a i
  have hb : weight m b = weight m a := by simp [weight,b,Int.natAbs_mul]
  have he' : aeval (-z) (row m b) = 0 := by
    rw [← he,row_value,row_value]
    apply sum_congr rfl
    intro i _
    simp only [b,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
    rw [mul_comm ((-1:ℂ)^i),mul_assoc,← mul_pow,neg_mul_neg,one_mul]
  rw [← hb]
  exact hl (neg_primitive hm hz) _ (by rwa [hb]) he'

end A60.Grid
end

noncomputable section
namespace A60.Grid
open Polynomial Finset
variable {p m k : ℕ} {z : ℂ}

theorem skew_split (hm : 0 < m) (a : ℕ → ℤ) (z : ℂ) :
    aeval z (row (2*m) a) =
      ∑ i ∈ range 2, aeval (z^2) (row m (slices 2 m 1 a i)) * z^i := by
  rw [row_value,reindex (by decide) hm (Nat.coprime_one_right 2)]
  apply sum_congr rfl
  intro i hi
  rw [row_value,sum_mul]
  apply sum_congr rfl
  intro j hj
  have h : posAt 2 m 1 i j = i+2*j := by
    rw [posAt,one_mul,Nat.mod_eq_of_lt]
    have := mem_range.mp hi
    have := mem_range.mp hj
    omega
  rw [slices,h,pow_add,pow_mul]
  ring

theorem skew_double (hm : 0 < m) (hl : SkewRule m) : SkewRule (2*m) := by
  intro z hz a hw he
  have hsubs (q : ℕ) (_ : q.Prime) (h : q ∣ 2) : q ∣ 2*m := dvd_mul_of_dvd_left h m
  rw [skew_split hm, residue_iff (by decide) (by omega) hsubs hz] at he
  rw [weight_slices (by decide) hm (Nat.coprime_one_right 2)] at hw ⊢
  apply separate_slices (by decide : 11 ≤ 11) hw
  intro i hi
  have hle := single_le_sum (f := fun j => weight m (slices 2 m 1 a j))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
  exact hl (hz.pow (by omega) rfl) _ (hle.trans hw) (he i hi)

def No357 (m : ℕ) : Prop := ∀ l, Nat.Prime l → l ∣ m → l = 2 ∨ 11 ≤ l

theorem skew_rule (hm : 0 < m) (hf : No357 m) : SkewRule m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hd : 2 ∣ m
    · have hn : 0 < m/2 := by omega
      have hh : SkewRule (m/2) := ih (m/2) (by omega) hn
        (fun l hl h => hf l hl (dvd_trans h (Nat.div_dvd_of_dvd hd)))
      have h : SkewRule (2*(m/2)) := skew_double hn hh
      rw [Nat.mul_div_cancel' hd] at h
      exact h
    · refine skew_odd (Nat.odd_iff.mpr (by omega)) (large_rule hm (by decide) ?_)
      intro l hl h
      exact (hf l hl h).resolve_left (by rintro rfl; contradiction)

end A60.Grid
end

noncomputable section
namespace A60.EvenCase
open Words Words.Table Finset Multiplier
variable {m N : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

theorem general_checks {s : ℚ} (h : FreeFour w 1) (hm : 2 ≤ m) (hn : 4*m ≤ N+1)
    (hs : s = 0 ∨ s = 1) (r : Recipe N S)
    (h0 : r.coeff 0 = massF m s 2)
    (he : ∀ i : Test m 1, r.coeff (request w i).packet = base s 2 (testVec i)) :
    RationalChecks (request w : Test m 1 → _)
      (requested (Checks.goal N) (Checks.goal N) (s * Checks.goal N))
      r (N * scaleD m s) := by
  obtain ⟨hd,_,hc⟩ := margin m s (by exact_mod_cast hm) hs
  have hN : 0 < N := by omega
  refine h.checks (by decide) _ _ _ (mul_pos (show (0:ℚ)<N by positivity) hd) ?_
  rw [h0]
  simp only [he]
  rw [base_cost _ _ (by decide : (0:ℚ)<2) hN]
  have ht : 4*(m:ℚ)-1 ≤ N := sub_le_iff_le_add.mpr (by exact_mod_cast hn)
  exact hc.trans_le (mul_le_mul_of_nonneg_right ht hd.le)

theorem Sparse.checks (h : Sparse w) (hm : 2 ≤ m) (hn : 4*m ≤ N+1) (s : ℚ)
    (hs : s = 0 ∨ s = 1) :
    RationalChecks (request w : Test m 1 → _)
      (requested (Checks.goal N) (Checks.goal N) (s * Checks.goal N))
      (evenSeed w s 2 (adjust m s)).asRecipe (N * scaleD m s) := by
  refine general_checks h.four hm hn hs _ ?_ ?_
  · have hz := h.coeff s 2 (Tone.zero N S) 0 (by simp [Tone.zero]) (by simp)
    simp only [Tone.zero,base_mass] at hz
    exact hz
  · intro i
    exact h.coeff s 2 (request w i) _ (freq_test w i).symm (test_size i).1

end A60.EvenCase
end

noncomputable section
namespace A60.EvenCase
open Words Words.Table Finset Multiplier
variable {m N : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

/-- The positive end and the negative reflected end of the band. -/
def skew (r : ℕ) (v : V (Fin m)) (i : ℕ) :=
  if h : i < m then v ⟨i,h⟩
  else if hj : i < r ∧ r-1-i < m then -v ⟨r-1-i,hj.2⟩ else 0

theorem skew_sum {r k : ℕ} (h : 2*m ≤ r) (hr : r ≤ k) (v : V (Fin m))
    {A : Type} [AddCommMonoid A] (f : ℕ → ℤ → A) (h0 : ∀ i, f i 0 = 0) :
    (∑ j ∈ range k, f j (skew r v j)) = ∑ i : Fin m,
      (f i.val (v i) + f (r-1-i.val) (-(v i))) := by
  let F (j : ℕ) := f j (skew r v j)
  have reduce : (∑ j ∈ range k, F j) = ∑ j ∈ range r, F j := by
    symm
    apply sum_subset (range_mono hr)
    intro j _ hj
    have := not_lt.mp (mt mem_range.mpr hj)
    simp [F,skew,show ¬j < m by omega,show ¬j < r by omega,h0]
  have left : (∑ j ∈ range (r-m), F j) = ∑ j ∈ range m, F j := by
    symm
    apply sum_subset (range_mono (by omega))
    intro j hj hj'
    have := mem_range.mp hj
    have := not_lt.mp (mt mem_range.mpr hj')
    simp [F,skew,show ¬j < m by omega,show ¬r-1-j < m by omega,h0]
  have both : (∑ j ∈ range r, F j) =
      (∑ j ∈ range (r-m), F j) + ∑ j ∈ range m, F (r-m+j) := by
    rw [← sum_range_add,show r-m+m = r by omega]
  rw [reduce,both,left,← sum_range_reflect (fun j => F (r-m+j)) m,
    ← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range (fun j => F (r-m+(m-1-j))) m,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hi : r-m+(m-1-i.val) = r-1-i.val := by omega
  have hl : skew r v i.val = v i := dif_pos i.isLt
  have hb : skew r v (r-1-i.val) = -v i := by
    rw [skew,dif_neg (by omega),dif_pos (by omega)]
    congr 2
    ext
    dsimp
    omega
  simp only [F,hi,hl,hb]

theorem skew_weight {r k : ℕ} (h : 2*m ≤ r) (hr : r ≤ k) (v : V (Fin m)) :
    Grid.weight k (skew r v) = 2*weight v := by
  rw [Grid.weight,skew_sum h hr v (fun _ a => a.natAbs) (fun _ => rfl)]
  simp [weight,sum_add_distrib,two_mul]

end A60.EvenCase
end

noncomputable section
namespace A60.EvenCase
open Words Words.Table Finset Multiplier
variable {m N : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

open Checks Polynomial
variable {p : ℕ}

theorem band_label (hN : N%2 = 1) (hp : p ≤ 1) (i : Fin (count N p)) :
    ((evenList N p hN hp i).freq : ℂ) = zeta N ^ (p+1) *
    ((zeta N ^ 2)^i.val - (zeta N ^ 2)^((N+1)/2-p-1-i.val)) := by
  have hi := i.isLt
  unfold count at hi
  let r : Fin N := ⟨2*i.val+p, by omega⟩
  change (eigenvalue r : ℂ) = _
  rw [← packet_value,modePacket,map_sub,map_pow,map_pow,aeval_X,mul_sub,← pow_mul,← pow_mul,
    ← pow_add,← pow_add]
  have h1 : r.val+1 = p+1+2*i.val := by dsimp [r];omega
  have h2 : N+1-(r.val+1) = p+1+2*((N+1)/2-p-1-i.val) := by dsimp [r];omega
  rw [h2,h1]

theorem band_eval (hN : N%2 = 1) (hp : p ≤ 1) (v : V (Fin (count N p))) :
    (freq (evenList N p hN hp) v : ℂ) =
      zeta N ^ (p+1) * aeval (zeta N ^ 2) (Grid.row ((N+1)/2) (skew ((N+1)/2-p) v)) := by
  have h : 2*count N p ≤ (N+1)/2-p := by unfold count;omega
  rw [Grid.row_value, skew_sum h (Nat.sub_le _ _) v (fun i a => (a:ℂ)* (zeta N ^ 2)^i)
    (by intro i;simp),mul_sum]
  simp only [freq,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast,
    band_label hN hp,Int.cast_neg]
  apply sum_congr rfl
  intro i _
  ring

theorem band_sparse (hN : N%2 = 1) (hp : p ≤ 1) (hf : Grid.No357 (N+1)) :
    Sparse (evenList N p hN hp) := by
  intro v hw he
  let k := (N+1)/2
  have hk : N+1 = 2*k := by dsimp [k];omega
  have hh : Grid.No357 k := fun l hl hd => hf l hl (by rw [hk]; exact dvd_mul_of_dvd_right hd _)
  have hn : 2*count N p ≤ k-p := by dsimp [k,count];omega
  have hw' := skew_weight hn (Nat.sub_le _ _) v
  have hz : IsPrimitiveRoot (zeta N ^ 2) (2*k) := (primitive_zeta N).pow (by omega) (by omega)
  have h0 := band_eval hN hp v
  rw [he,Complex.ofReal_zero,eq_comm,mul_eq_zero] at h0
  have nz : zeta N ^ (p+1) ≠ 0 := pow_ne_zero _ ((primitive_zeta N).ne_zero (by omega))
  have hh' := Grid.skew_rule (by omega : 0 < k) hh hz (skew (k-p) v)
    (by rw [hw'];omega) (h0.resolve_left nz)
  rw [hw'] at hh'
  apply weight_eq_zero.mp
  rcases hh' with h|⟨_,⟨x,h⟩⟩ <;> omega

end A60.EvenCase
end

noncomputable section
namespace A60.EvenCase
open Words Words.Table Finset Multiplier
variable {m N : ℕ} {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

open Checks

theorem group {p : ℕ} (hN : N%2 = 1) (hp : p ≤ 1) (hf : Grid.No357 (N+1))
    (hm : 2 ≤ count N p) (s : ℚ) (hs : s = 0 ∨ s = 1) :
    Group N p hN hp s := by
  have h := band_sparse hN hp hf
  have hn : 4*count N p ≤ N+1 := by unfold count;omega
  have ha := (margin (count N p) s (by exact_mod_cast hm) hs).2.1
  refine ⟨2,adjust (count N p) s,N*scaleD (count N p) s,by decide,ha,?_⟩
  rw [evenWeight,if_neg (by omega)]
  exact h.checks hm hn s hs

theorem valid (hn : 9 ≤ N) (he : N%2 = 1) (hf : Grid.No357 (N+1)) : Valid N := by
  rw [Valid,dif_pos he]
  exact ⟨group he _ hf (by unfold count; omega) _ (Or.inl rfl),
    group he _ hf (by unfold count;omega) _ (Or.inr rfl)⟩

theorem even_law (hn : 9 ≤ N) (he : N%2 = 1) (hf : Grid.No357 (N+1)) : SmallLaw N :=
  (uniform_of_valid (valid hn he hf)).compress

theorem no357_of_coprime (hc : (N+1).Coprime 105) : Grid.No357 (N+1) := by
  intro p hp hd
  by_cases h : p = 2
  · exact Or.inl h
  right
  by_contra! h'
  have hd' : p ∣ 105 := by
    interval_cases p <;> first | decide | contradiction
  exact hp.ne_one (Nat.eq_one_of_dvd_one (hc ▸ Nat.dvd_gcd hd hd'))

theorem coprime_105_valid (hn : 9 ≤ N) (hc : (N+1).Coprime 105) : Valid N := by
  have hf := no357_of_coprime hc
  by_cases he : N%2 = 1
  · exact valid hn he hf
  apply large_valid (by omega)
  intro l hl hd
  exact (hf l hl hd).resolve_left (by rintro rfl;omega)

theorem coprime_105_law (hn : 9 ≤ N) (hc : (N+1).Coprime 105) : SmallLaw N :=
  (uniform_of_valid (coprime_105_valid hn hc)).compress

theorem path87 : SmallLaw 87 := coprime_105_law (by decide) (by decide)

end A60.EvenCase
end
