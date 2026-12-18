import A60.Values
import A60.SmallGrid

open A60.PathWalk

/-! Classification of short integer relations when all prime divisors
    are large. No restriction on the number of factors or multiplicities. -/
noncomputable section
namespace A60.Grid
open Polynomial Finset

variable {p m k : ℕ} {z : ℂ}

def posAt (p m k i j : ℕ) := (k*i+p*j) % (p*m)

def slices (p m k : ℕ) (a : ℕ → ℤ) (i j : ℕ) := a (posAt p m k i j)

theorem index_inj (hp : 0 < p) (hc : p.Coprime k) :
    Set.InjOn (fun x : ℕ × ℕ => posAt p m k x.1 x.2)
      (↑(range p ×ˢ range m) : Set (ℕ × ℕ)) := by
  rintro ⟨i,j⟩ hij ⟨a,b⟩ hab he
  simp only [mem_coe,mem_product,mem_range] at hij hab
  change k*i+p*j ≡ k*a+p*b [MOD p*m] at he
  have h₁ : k*i ≡ k*a [MOD p] := Nat.ModEq.add_right_cancel
    ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right p j)).trans
     (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right p b)).symm) (he.of_mul_right m)
  have hi := (h₁.cancel_left_of_coprime hc).eq_of_lt_of_lt hij.1 hab.1
  subst a
  have hj := (Nat.ModEq.mul_left_cancel' hp.ne'
    (Nat.ModEq.add_left_cancel (Nat.ModEq.refl (k*i)) he)).eq_of_lt_of_lt hij.2 hab.2
  subst b
  rfl

theorem index_image (hp : 0 < p) (hm : 0 < m) (hc : p.Coprime k) :
    (range p ×ˢ range m).image (fun x => posAt p m k x.1 x.2) = range (p*m) := by
  apply eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hp hm))
  rw [card_image_of_injOn (index_inj hp hc),card_product,card_range,card_range,card_range]

theorem reindex {A : Type} [AddCommMonoid A] (hp : 0 < p) (hm : 0 < m)
    (hc : p.Coprime k) (f : ℕ → A) :
    (∑ i ∈ range (p*m), f i) = ∑ i ∈ range p, ∑ j ∈ range m, f (posAt p m k i j) := by
  rw [← index_image hp hm hc,sum_image (index_inj hp hc),sum_product]

theorem weight_slices (hp : 0 < p) (hm : 0 < m) (hc : p.Coprime k) (a : ℕ → ℤ) :
    weight (p*m) a = ∑ i ∈ range p, weight m (slices p m k a i) :=
  reindex hp hm hc (fun i => (a i).natAbs)

theorem row_value (a : ℕ → ℤ) (m : ℕ) (z : ℂ) :
    aeval z (row m a) = ∑ i ∈ range m, (a i : ℂ)*z^i := by
  simp [row]

theorem eval_slices (hp : 0 < p) (hm : 0 < m) (hc : p.Coprime k)
    (hz : IsPrimitiveRoot z (p*m)) (a : ℕ → ℤ) :
    aeval z (row (p*m) a) =
      ∑ i ∈ range p, aeval (z^p) (row m (slices p m k a i)) * (z^k)^i := by
  rw [row_value, reindex hp hm hc]
  refine sum_congr rfl fun i _ => ?_
  rw [row_value,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  unfold slices posAt
  rw [mod_power hz (Nat.mod_modEq _ _), pow_add, pow_mul, pow_mul]
  ring

end A60.Grid
end

noncomputable section
namespace A60.Grid
open Polynomial Finset
variable {p m k : ℕ} {z : ℂ}

/-- Every nonzero relation of total weight at most twenty is an
    odd-weight relation of weight at least k. -/
def LargeRule (m k : ℕ) : Prop :=
  ∀ {z : ℂ}, IsPrimitiveRoot z m → ∀ a, weight m a ≤ 20 →
    aeval z (row m a) = 0 →
      weight m a = 0 ∨ (k ≤ weight m a ∧ Odd (weight m a))

theorem separate_slices {w : ℕ → ℕ} (hk : 11 ≤ k)
    (hw : (∑ i ∈ range p, w i) ≤ 20)
    (h : ∀ i, i < p → w i = 0 ∨ (k ≤ w i ∧ Odd (w i))) :
    (∑ i ∈ range p, w i) = 0 ∨ (k ≤ ∑ i ∈ range p, w i) ∧ Odd (∑ i ∈ range p, w i) := by
  by_cases h0 : ∀ i, i < p → w i = 0
  · exact Or.inl (sum_eq_zero fun i hi => h0 i (mem_range.mp hi))
  push Not at h0
  obtain ⟨i,hi,hne⟩ := h0
  have hwi := (h i hi).resolve_left hne
  right
  rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
  · exact hwi
  · intro j hj hji
    have hsum := sum_erase_add (range p) w (mem_range.mpr hi)
    have hle := single_le_sum (f := w) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨hji,hj⟩ : j ∈ (range p).erase i)
    have hj' := h j (mem_range.mp hj)
    omega

theorem row_difference (a b : ℕ → ℤ) (m : ℕ) :
    weight m (fun j => a j - b j) ≤ weight m a + weight m b := by
  unfold weight
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by dsimp only; omega

theorem equal_rows (hl : LargeRule m k) (hz : IsPrimitiveRoot z m)
    (a b : ℕ → ℤ) (hw : weight m a + weight m b ≤ 20)
    (hk : weight m a + weight m b < k)
    (he : aeval z (row m a) = aeval z (row m b)) :
    ∀ j, j < m → a j = b j := by
  have hsub : aeval z (row m (fun j => a j - b j)) = 0 := by
    rw [row_value,row_value] at he
    simp only [row_value,Int.cast_sub,sub_mul,sum_sub_distrib,he,sub_self]
  have hle := row_difference a b m
  have hu := hl hz _ (hle.trans hw) hsub
  have hzero : weight m (fun j => a j - b j) = 0 := by omega
  intro j hj
  have he' := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Nat.zero_le (a i - b i).natAbs)).mp hzero j (mem_range.mpr hj)
  omega

theorem row_budget {a : ℕ → ℕ → ℤ} (h : ∀ i, i < p → 1 ≤ weight m (a i))
    (hw : (∑ i ∈ range p, weight m (a i)) ≤ 20) {i : ℕ} (hi : i < p) :
    weight m (a i) + p ≤ 21 := by
  have hea := sum_erase_add (range p) (fun i => weight m (a i)) (mem_range.mpr hi)
  have hlo : ((range p).erase i).card ≤ ∑ j ∈ (range p).erase i, weight m (a j) := by
    simpa using sum_le_sum (s := (range p).erase i) (f := fun _ => 1)
      (g := fun j => weight m (a j))
      (fun j hj => h j (mem_range.mp (mem_erase.mp hj).2))
  rw [card_erase_of_mem (mem_range.mpr hi), card_range] at hlo
  omega

end A60.Grid
end

noncomputable section
namespace A60.Grid
open Polynomial Finset
variable {p m k : ℕ} {z : ℂ}

theorem zero_slices (hk : 11 ≤ k) (hl : LargeRule m k)
    (hz : IsPrimitiveRoot z m) (a : ℕ → ℕ → ℤ)
    (hw : (∑ i ∈ range p, weight m (a i)) ≤ 20)
    (hz' : ∀ i, i < p → aeval z (row m (a i)) = 0) :
    (∑ i ∈ range p, weight m (a i)) = 0 ∨
    (k ≤ ∑ i ∈ range p, weight m (a i)) ∧ Odd (∑ i ∈ range p, weight m (a i)) := by
  apply separate_slices hk hw
  intro i hi
  have hle := single_le_sum (f := fun j => weight m (a j))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
  exact hl hz (a i) (hle.trans hw) (hz' i hi)

theorem common_slices (hp : p.Prime) (hp' : 11 ≤ p) (hl : LargeRule m (p+1))
    (hz : IsPrimitiveRoot z m) (a : ℕ → ℕ → ℤ)
    (hw : (∑ i ∈ range p, weight m (a i)) ≤ 20)
    (he : ∀ i, i < p → aeval z (row m (a i)) = aeval z (row m (a 0)))
    (hne : aeval z (row m (a 0)) ≠ 0) :
    (∑ i ∈ range p, weight m (a i)) = p ∧ Odd p := by
  have ha (i) (hi : i < p) : 1 ≤ weight m (a i) := by
    by_contra! h
    have he' := he i hi
    rw [weight_zero (a i) (by omega), map_zero] at he'
    exact hne he'.symm
  obtain ⟨j,hj,hj'⟩ := sparse_row (p := p) (fun i => weight m (a i)) 2 (by omega)
  have he' (i) (hi : i < p) : weight m (a i) = 1 := by
    have hb := row_budget ha hw hi
    have hji := ha j hj
    have hr := equal_rows hl hz (a i) (a j) (by omega) (by omega)
      ((he i hi).trans (he j hj).symm)
    calc
      _ = weight m (a j) := sum_congr rfl fun r h => by rw [hr r (mem_range.mp h)]
      _ = 1 := by omega
  rw [sum_congr rfl (g := fun _ => 1) (fun i hi => he' i (mem_range.mp hi))]
  exact ⟨by simp,hp.odd_of_ne_two (by omega)⟩

theorem repeated (hp : p.Prime) (hm : 0 < m) (hpm : p ∣ m)
    (hk : 11 ≤ k) (hl : LargeRule m k) : LargeRule (p*m) k := by
  intro z hz a hw he
  have hsubs (q : ℕ) (hq : q.Prime) (h : q ∣ p) : q ∣ m := by
    have := (Nat.dvd_prime hp).mp h
    rcases this with h|h
    · exact (hq.ne_one h).elim
    · exact h ▸ hpm
  have he₁ := eval_slices hp.pos hm (Nat.coprime_one_right p) hz a
  simp only [pow_one] at he₁
  rw [he₁,residue_iff hp.pos hm hsubs hz] at he
  rw [weight_slices hp.pos hm (Nat.coprime_one_right p)] at hw ⊢
  exact zero_slices hk hl (hz.pow (Nat.mul_pos hp.pos hm) rfl) _ hw he

theorem distinct (hp : p.Prime) (hm : 0 < m) (hc : p.Coprime m)
    (hk : 11 ≤ k) (hp' : k ≤ p) (hl : LargeRule m (p+1)) :
    LargeRule (p*m) k := by
  intro z hz a hw he
  have hr : IsPrimitiveRoot (z^p) m := hz.pow (Nat.mul_pos hp.pos hm) rfl
  rw [eval_slices hp.pos hm hc hz, slice_iff hp hm hc hz] at he
  rw [weight_slices hp.pos hm hc] at hw ⊢
  by_cases hn : aeval (z^p) (row m (slices p m m a 0)) = 0
  · have h := zero_slices (k := p+1) (by omega) hl hr _ hw
      (fun i hi => (he i hi).trans hn)
    exact h.imp_right fun ⟨hw',ho⟩ => ⟨by omega,ho⟩
  · obtain ⟨heq,ho⟩ := common_slices hp (by omega) hl hr _ hw he hn
    rw [heq]
    exact Or.inr ⟨hp',ho⟩

end A60.Grid
end

noncomputable section
namespace A60.Grid
open Polynomial Finset

def FactorsAbove (q k : ℕ) : Prop := ∀ p, Nat.Prime p → p ∣ q → k ≤ p

/-- A sharp parity restriction for every integer modulus having no
    prime divisors below eleven. -/
theorem large_rule {q k : ℕ} (hq : 0 < q) (hk : 11 ≤ k) (hf : FactorsAbove q k) :
    LargeRule q k := by
  induction q using Nat.strong_induction_on generalizing k with
  | h q ih =>
    by_cases hq1 : q = 1
    · subst q
      intro _ a _ he
      left
      have h : a 0 = 0 := by simpa [row_value] using he
      simp [weight,h]
    let p := q.minFac
    let m := q/p
    have hp : Nat.Prime p := Nat.minFac_prime hq1
    have hd : p ∣ q := Nat.minFac_dvd q
    have heq : p*m = q := Nat.mul_div_cancel' hd
    have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hq hd) hp.pos
    have hlt : m < q := Nat.div_lt_self hq hp.one_lt
    have hsub (l) (hl : l ∣ m) : l ∣ q := by rw [← heq]; exact dvd_mul_of_dvd_right hl p
    have hkp := hf p hp hd
    by_cases hd' : p ∣ m
    · have hr : LargeRule (p*m) k := repeated hp hm hd' hk (ih m hlt hm hk
        (fun l hl h => hf l hl (hsub l h)))
      rw [heq] at hr
      exact hr
    · have hlarge : FactorsAbove m (p+1) := by
        intro l hl hd₁
        have hle : p ≤ l := Nat.minFac_le_of_dvd hl.two_le (hsub l hd₁)
        have hne : p ≠ l := by intro e; exact hd' (e.symm ▸ hd₁)
        omega
      have hr : LargeRule (p*m) k := distinct hp hm (hp.coprime_iff_not_dvd.mpr hd') hk hkp
        (ih m hlt hm (by omega) hlarge)
      rw [heq] at hr
      exact hr

end A60.Grid
end

noncomputable section
namespace A60.Words
open Finset Polynomial
variable {m N : ℕ}

/-- Expand the representative labels 1..m to the full symmetric
    polynomial, with no coefficient at zero. -/
def mirror (v : V (Fin m)) (k : ℕ) : ℤ :=
  if h₀ : k = 0 then 0 else
  if h : k ≤ m then v ⟨k-1,by omega⟩ else if hj : 2*m-k < m then v ⟨2*m-k,hj⟩ else 0

theorem mirror_first (v : V (Fin m)) (i : Fin m) : mirror v (i.val+1) = v i := by
  simp [mirror,show i.val+1 ≤ m by omega]

theorem mirror_last (v : V (Fin m)) (i : Fin m) : mirror v (2*m-i.val) = v i := by
  rw [mirror, dif_neg (by omega), dif_neg (by omega),dif_pos (by omega)]
  exact congrArg v (Fin.ext (by dsimp; omega))

theorem sum_odd_range {A : Type} [AddCommMonoid A] (m : ℕ) (f : ℕ → A) :
    (∑ j ∈ range (2*m+1), f j) =
      f 0 + ∑ i : Fin m, (f (i.val+1) + f (2*m-i.val)) := by
  rw [sum_range_succ', add_comm, show 2*m = m+m by omega, sum_range_add,
    ← sum_range_reflect (fun j => f (m+j+1)) m,
    ← Fin.sum_univ_eq_sum_range (fun j => f (j+1)) m,
    ← Fin.sum_univ_eq_sum_range (fun j => f (m+(m-1-j)+1)) m, sum_add_distrib]
  refine congrArg (_ + ·) (congrArg (_ + ·) (sum_congr rfl fun i _ => ?_))
  exact congrArg f (by omega)

theorem mirror_weight (v : V (Fin m)) : Grid.weight (2*m+1) (mirror v) = 2*weight v := by
  rw [Grid.weight, sum_odd_range]
  simp only [mirror_first,mirror_last,show mirror v 0 = 0 by simp [mirror],
    Int.natAbs_zero,zero_add,sum_add_distrib, weight]
  rw [two_mul]

theorem zeta_half (N : ℕ) : zeta N ^ (N+1) = -1 := by
  unfold zeta
  rw [← Complex.exp_nat_mul]
  convert Complex.exp_pi_mul_I using 2
  push_cast
  have h : (N : ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : N+1 ≠ 0)
  field_simp

theorem odd_label (_he : N%2 = 0) (i : Fin (N/2)) :
    ((Checks.oddList N i).freq : ℂ) =
      (zeta N ^ 2)^(i.val+1) + (zeta N ^ 2)^(N-i.val) := by
  let r : Fin N := ⟨2*i.val+1, by omega⟩
  change (eigenvalue r : ℂ) = _
  rw [← packet_value,modePacket,map_sub,map_pow,map_pow,aeval_X,← pow_mul,← pow_mul]
  have h₁ : 2*(i.val+1) = r.val+1 := by dsimp [r]; omega
  have h₂ : 2*(N-i.val) = (N+1-(r.val+1))+(N+1) := by dsimp [r]; omega
  rw [h₁,h₂,pow_add _ _ (N+1), zeta_half]
  ring

theorem odd_eval (he : N%2 = 0) (v : V (Fin (N/2))) :
    aeval (zeta N ^ 2) (Grid.row (N+1) (mirror v)) =
      (freq (Checks.oddList N) v : ℂ) := by
  rw [Grid.row_value,show N+1 = 2*(N/2)+1 by omega,sum_odd_range]
  simp only [mirror_first,mirror_last,show mirror v 0 = 0 by simp [mirror],
    Int.cast_zero,zero_mul,zero_add, freq,Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_intCast,odd_label he,mul_add]
  refine sum_congr rfl fun i _ => ?_
  rw [show 2*(N/2)-i.val = N-i.val by omega]

end A60.Words
end

namespace A60
open Grid Words Polynomial
variable {N : ℕ}

theorem all_large_sparse (he : N%2 = 0) (hf : FactorsAbove (N+1) 11) :
    OddSparse (Checks.oddList N) := by
  intro v hw _ hz
  have hr : IsPrimitiveRoot (zeta N ^ 2) (N+1) :=
    (primitive_zeta N).pow (by omega) rfl
  have heq : aeval (zeta N ^ 2) (Grid.row (N+1) (mirror v)) = 0 := by
    rw [odd_eval he,hz,Complex.ofReal_zero]
  have hw' : Grid.weight (N+1) (mirror v) = 2*Words.weight v := by
    rw [show N+1 = 2*(N/2)+1 by omega,mirror_weight]
  have h := large_rule (show 0 < N+1 by omega) (by decide : 11 ≤ 11) hf hr (mirror v)
    (by omega) heq
  apply weight_eq_zero.mp
  rcases h with h | ⟨_,⟨u,hu⟩⟩ <;> omega

theorem large_valid (hn : 2 ≤ N) (hf : FactorsAbove (N+1) 11) : Checks.Valid N := by
  have h2 : ¬ 2 ∣ N+1 := fun h => by have := hf 2 (by decide) h; omega
  have h3 : ¬ 3 ∣ N+1 := fun h => by have := hf 3 (by decide) h; omega
  have he : N%2 = 0 := by omega
  exact odd_sparse_valid he (by omega) (by omega) (all_large_sparse he hf)

/-- Uniform average mixing with at most floor(N²/4)+1 positive times
    when every prime divisor of N+1 is at least eleven. -/
theorem large_law (hn : 2 ≤ N) (hf : FactorsAbove (N+1) 11) : SmallLaw N :=
  (Checks.uniform_of_valid (large_valid hn hf)).compress

theorem coprime_210_law (hn : 2 ≤ N) (hc : (N+1).Coprime 210) : SmallLaw N := by
  apply large_law hn
  intro p hp hd
  by_contra! h
  have hd' : p ∣ 210 := by
    interval_cases p <;> first | decide | norm_num at hp
  exact hp.ne_one (Nat.eq_one_of_dvd_one (hc ▸ Nat.dvd_gcd hd hd'))

theorem path142 : SmallLaw 142 := coprime_210_law (by decide) (by decide)

end A60
