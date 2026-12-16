import A60.Large

/-! A partition into t disjoint triples and one free slot. The location
    of the slots is arbitrary here. We later use the actual path labels. -/
noncomputable section
namespace A60.Triples
open Finset Words Words.Table

abbrev Slot (t : ℕ) := Option (Fin t × Fin 3)
abbrev Layout (m t : ℕ) := Slot t ≃ Fin m
variable {m t : ℕ} (e : Layout m t)

def tag (i : Fin m) : Option (Fin t) := (e.symm i).map Prod.fst

@[simp] theorem tag_free : tag e (e none) = none := by simp [tag]
@[simp] theorem tag_at (x : Fin t) (r : Fin 3) : tag e (e (some (x,r))) = some x := by simp [tag]

theorem sum_tags {A : Type} [AddCommMonoid A] (F : Option (Fin t) → A) :
    (∑ i, F (tag e i)) = F none + 3 • (∑ x, F (some x)) := by
  rw [← e.sum_comp (fun i => F (tag e i)), Fintype.sum_option,Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three,tag_free,tag_at,sum_add_distrib]
  rw [show (3:ℕ) = 1+1+1 by decide,add_smul,add_smul,one_smul]

def fill (h : V (Fin t)) : V (Fin m) := fun i => (tag e i).elim 0 h

@[simp] theorem fill_free (h : V (Fin t)) : fill e h (e none) = 0 := by simp [fill]
@[simp] theorem fill_at (h : V (Fin t)) (x : Fin t) (r : Fin 3) :
    fill e h (e (some (x,r))) = h x := by simp [fill]

theorem fill_injective : Function.Injective (fill e) := by
  intro h g he
  ext x
  simpa using congrFun he (e (some (x,0)))

theorem fill_sub (h g : V (Fin t)) : fill e (h-g) = fill e h - fill e g := by
  ext i
  simp only [fill,Pi.sub_apply]
  cases tag e i <;> rfl

@[simp] theorem fill_zero : fill e 0 = 0 := by
  ext i
  simp only [fill]
  cases tag e i <;> rfl

theorem fill_charge (h : V (Fin t)) : charge (fill e h) = 3*charge h := by
  simpa [charge,fill] using sum_tags e (fun u => u.elim (0:ℤ) h)

theorem fill_weight (h : V (Fin t)) : weight (fill e h) = 3*weight h := by
  simpa [weight,fill] using sum_tags e (fun u => (u.elim (0:ℤ) h).natAbs)

theorem fill_shape (h : V (Fin t)) : shape (fill e h) = 3 • shape h := by
  simpa [shape,fill] using sum_tags e (fun u => atom (u.elim (0:ℤ) h).natAbs)

def line (x : Fin t) := fill e (unit x)
def rel (x y : Fin t) := line e x - line e y

theorem line_apply (x : Fin t) (i : Fin m) :
    line e x i = if tag e i = some x then 1 else 0 := by
  unfold line fill
  cases tag e i <;> simp [unit]

theorem rel_shape {x y : Fin t} (h : x ≠ y) :
    shape (rel e x y) = M [1,1,1,1,1,1] := by
  rw [rel,line,line,← fill_sub,fill_shape, shape_diff h]
  decide +kernel

theorem rel_charge (x y : Fin t) : charge (rel e x y) = 0 := by
  simp [rel,line,fill_charge]

theorem rel_weight {x y : Fin t} (h : x ≠ y) : weight (rel e x y) = 6 := by
  rw [← shape_sum,rel_shape e h]
  decide +kernel

end A60.Triples
end

noncomputable section
namespace A60.Triples
open Finset Words Words.Table Multiplier
variable {m t N : ℕ} {S : AddSubgroup ℝ} {e : Layout m t} {w : Fin m → Tone N S}

theorem one_unit (f : V (Fin t)) (h : ∀ i, 0 ≤ f i) (h1 : ∑ i, f i = 1) :
    ∃ i, f = unit i := by
  obtain ⟨i,hi⟩ : ∃ i, 0 < f i := by
    by_contra! hh
    have := sum_nonpos (s := univ) (fun i _ => hh i)
    omega
  have hs := sum_erase_add univ f (mem_univ i)
  have hn := sum_nonneg (s := univ.erase i) (fun j _ => h j)
  have hz : ∑ j ∈ univ.erase i, f j = 0 := by omega
  refine ⟨i,?_⟩
  ext j
  by_cases hj : j = i
  · subst j
    simp [unit,show f i = 1 by omega]
  · simpa [unit,hj] using
      (sum_eq_zero_iff_of_nonneg (fun j _ => h j)).mp hz j (mem_erase.mpr ⟨hj,mem_univ j⟩)

theorem balanced (v : V (Fin t)) (hw : weight v ≤ 3) (hc : charge v = 0) :
    v = 0 ∨ ∃ i j, i ≠ j ∧ v = unit i - unit j := by
  by_cases hv : v = 0
  · exact Or.inl hv
  have hn := mt weight_eq_zero.mp hv
  let a (i : Fin t) := max (v i) 0
  let b (i : Fin t) := max (-(v i)) 0
  have he : v = a-b := by ext i; simp only [a,b,Pi.sub_apply]; omega
  have hab : (∑ i, a i) - (∑ i, b i) = 0 := by rw [he,charge_sub] at hc; exact hc
  have hp : (∑ i, a i) + (∑ i, b i) = (weight v:ℤ) := by
    rw [← sum_add_distrib,weight,Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    dsimp [a,b]
    omega
  obtain ⟨i,hi⟩ := one_unit a (fun _ => le_max_right _ _) (by omega)
  obtain ⟨j,hj⟩ := one_unit b (fun _ => le_max_right _ _) (by omega)
  rw [hi,hj] at he
  exact Or.inr ⟨i,j,by rintro rfl; simp at he; contradiction,he⟩

structure Pure (e : Layout m t) (w : Fin m → Tone N S) : Prop where
  all : ∀ v, weight v ≤ 10 → freq w v = 0 → ∃ h, v = fill e h
  lines : ∀ x, freq w (line e x) = 0

theorem Pure.four (h : Pure e w) : FreeFour w 0 := by
  intro v hv hc h0
  obtain ⟨f,rfl⟩ := h.all v (by omega) h0
  rw [fill_weight] at hv
  have hp := hc rfl
  rw [fill_charge] at hp
  have he : (weight f : ℤ) % 2 = charge f % 2 := by
    unfold weight charge
    rw [Nat.cast_sum]
    suffices heq : ∀ s : Finset (Fin t), (∑ i ∈ s, ((f i).natAbs:ℤ)) % 2 =
        (∑ i ∈ s, f i) % 2 from heq univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [sum_insert hi,sum_insert hi]; omega
  rw [weight_eq_zero.mp (show weight f = 0 by omega),fill_zero]

end A60.Triples
end

noncomputable section
namespace A60.Triples
open Finset Words Words.Table Multiplier
variable {m t N : ℕ} {S : AddSubgroup ℝ} {e : Layout m t} {w : Fin m → Tone N S}

def pairs (t : ℕ) : Finset (Fin t × Fin t) := univ.filter fun p => p.1 ≠ p.2
def relations (e : Layout m t) : Finset (V (Fin m)) :=
  insert 0 ((pairs t).image fun p => rel e p.1 p.2)

theorem Pure.covers (h : Pure e w) : Covers w (relations e) true := by
  intro v hv hc
  simp only [relations,mem_insert,mem_image,pairs,mem_filter,mem_univ,true_and]
  constructor
  · rintro (rfl|⟨⟨x,y⟩,_,rfl⟩)
    · simp
    · simp [rel,h.lines]
  · intro hz
    obtain ⟨f,rfl⟩ := h.all v hv hz
    rw [fill_weight] at hv
    have hp := hc rfl
    rw [fill_charge] at hp
    rcases balanced f (by omega) (by omega) with rfl|⟨i,j,hij,rfl⟩
    · exact Or.inl (fill_zero e)
    · exact Or.inr ⟨(i,j),hij,(fill_sub e _ _).symm⟩

theorem pair_unique {i j k l : Fin t} (h : i ≠ j)
    (he : unit i - unit j = unit k - unit l) : i = k ∧ j = l := by
  have hi : i = k := by
    by_contra hk
    have := congrFun he i
    simp [unit,h,hk] at this
    split_ifs at this; omega
  subst k
  exact ⟨rfl,unit_injective (sub_right_inj.mp he)⟩

def off (f : Fin t → Fin t → ℚ) := ∑ i, ∑ j ∈ univ.erase i, f i j

theorem sum_relations (e : Layout m t) (f : V (Fin m) → ℚ) :
    (∑ r ∈ relations e, f r) = f 0 + off fun i j => f (rel e i j) := by
  have hn : 0 ∉ (pairs t).image (fun p => rel e p.1 p.2) := by
    simp only [mem_image,pairs,mem_filter,mem_univ,true_and]
    rintro ⟨p,hp,he⟩
    have hw := rel_weight e hp
    rw [he,weight_zero] at hw
    contradiction
  have hin : Set.InjOn (fun p : Fin t × Fin t => rel e p.1 p.2) (pairs t) := by
    rintro ⟨x,y⟩ hp ⟨u,v⟩ _ he
    have hxy : x ≠ y := (mem_filter.mp hp).2
    change rel e x y = rel e u v at he
    unfold rel line at he
    rw [← fill_sub,← fill_sub] at he
    obtain ⟨rfl,rfl⟩ := pair_unique hxy (fill_injective e he)
    rfl
  rw [relations,sum_insert hn,sum_image hin,pairs,sum_filter,Fintype.sum_prod_type,off]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← sum_filter,show univ.filter (fun j => i ≠ j) = univ.erase i by ext; simp [ne_comm]]

theorem off_eq (f : Fin t → Fin t → ℚ) :
    off f = (∑ i, ∑ j, f i j) - ∑ i, f i i := by
  rw [off,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => eq_sub_of_add_eq (sum_erase_add _ _ (mem_univ i))

end A60.Triples
end

noncomputable section
namespace A60.Triples
open Finset Words Words.Table Multiplier
variable {m t N : ℕ} {S : AddSubgroup ℝ} {e : Layout m t} {w : Fin m → Tone N S}

def shifted (x y : ℤ) : Shape :=
  atom (y+1).natAbs + ((atom (x-1).natAbs + (M [1,1,1,1,1,1]).erase x.natAbs).erase y.natAbs)

theorem shift_shape (e : Layout m t) {a b : Fin m} {i j : Fin t} (hab : a ≠ b) (hij : i ≠ j) :
    shape (unit a - unit b - rel e i j) = shifted (rel e i j a) (rel e i j b) := by
  rw [← shape_neg, show -(unit a - unit b - rel e i j) = rel e i j - unit a + unit b by abel,
    shape_plus, shape_minus, rel_shape e hij,Pi.sub_apply,show unit a b = 0 from if_neg hab.symm,
    sub_zero]
  rfl

def flag (u : Option (Fin t)) (i : Fin t) : ℚ := if u = some i then 1 else 0

/-- Expansion by incidence of the two queried slots in the ordered pair of triples. -/
def inc (n u v s r : ℚ) :=
  576 + (-72*n - 2304)*(u+r) - 288*(v+s) +
  (36*n+1248)*(u*s+v*r) + (92*n^2+144*n+5664)*(u*r) + 144*(v*s)

theorem shift0 : shifted (1) (-1) = M [1,1,1,1] := by decide +kernel
theorem shift1 : shifted (-1) (1) = M [1,1,1,1,2,2] := by decide +kernel
theorem shift2 : shifted (1) (1) = M [1,1,1,1,2] := by decide +kernel
theorem shift3 : shifted (-1) (-1) = M [1,1,1,1,2] := by decide +kernel
theorem shift4 : shifted (1) (0) = M [1,1,1,1,1,1] := by decide +kernel
theorem shift5 : shifted (0) (-1) = M [1,1,1,1,1,1] := by decide +kernel
theorem shift6 : shifted (-1) (0) = M [1,1,1,1,1,1,2] := by decide +kernel
theorem shift7 : shifted (0) (1) = M [1,1,1,1,1,1,2] := by decide +kernel
theorem shift8 : shifted (0) (0) = M [1,1,1,1,1,1,1,1] := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem shifted_value (n : ℚ) (e : Layout m t) (a b : Fin m) {i j : Fin t} (hij : i ≠ j) :
    oddValue n (shifted (rel e i j a) (rel e i j b)) =
      inc n (flag (tag e a) i) (flag (tag e a) j) (flag (tag e b) i) (flag (tag e b) j) := by
  simp only [rel,Pi.sub_apply,line_apply,flag,inc]
  have he (u : Option (Fin t)) :
      (u = some i ∧ u ≠ some j) ∨ (u ≠ some i ∧ u = some j) ∨ (u ≠ some i ∧ u ≠ some j) := by
    by_cases hu : u = some i <;> by_cases hv : u = some j <;> simp_all
  rcases he (tag e a) with ⟨ha,ha'⟩|⟨ha,ha'⟩|⟨ha,ha'⟩ <;>
    rcases he (tag e b) with ⟨hb,hb'⟩|⟨hb,hb'⟩|⟨hb,hb'⟩ <;>
    simp [ha,ha',hb,hb',hij,Ne.symm hij,shift0,shift1,shift2,shift3,shift4,shift5,shift6,
      shift7,shift8,odd_1111,odd_11112,odd_111111,odd_1111112,odd_111122,odd_11111111] <;> ring

end A60.Triples
end

noncomputable section
namespace A60.Triples
open Finset Words Words.Table Multiplier
variable {m t N : ℕ} {S : AddSubgroup ℝ} {e : Layout m t} {w : Fin m → Tone N S}

def massAdj (t : ℚ) := -216*t^3-1584*t^2+1800*t
def same (t : ℚ) := 360*t^2-3120*t+2760
def across (t : ℚ) := 972*t^2-4488*t+11372
def edge (t : ℚ) := 360*t^2-3024*t+2664

def extra (a b : Option (Fin t)) : ℚ :=
  if a = b then same t else if a = none ∨ b = none then edge t else across t

def total (n t u v d : ℚ) :=
  576*t*(t-1) + (-72*n-2304-288)*(t-1)*(u+v) +
  (36*n+1248)*2*(t-1)*d + (92*n^2+144*n+5664+144)*(u*v-d)

theorem sum_inc (n : ℚ) (f g : Fin t → ℚ) :
    (off fun i j => inc n (f i) (f j) (g i) (g j)) =
    total n t (∑ i, f i) (∑ i, g i) (∑ i, f i * g i) := by
  rw [off_eq]
  simp only [inc, total, sum_add_distrib, sum_sub_distrib, sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,← mul_sum,← sum_mul]
  ring

theorem sum_flags (t : ℕ) (a b : Option (Fin t)) (h : a ≠ none ∨ b ≠ none) :
    (off fun i j => inc (3*t+1) (flag a i) (flag a j) (flag b i) (flag b j)) = extra a b := by
  rw [sum_inc]
  cases a <;> cases b
  · simp at h
  · simp [extra,flag,edge,total]; ring
  · simp [extra,flag,edge,total]; ring
  · rename_i x y
    by_cases he : x = y
    · subst y
      simp [extra,flag,same,total]
      ring
    · simp [extra,flag,across,total,he]
      ring

theorem has_tag (e : Layout m t) {a b : Fin m} (hab : a ≠ b) :
    tag e a ≠ none ∨ tag e b ≠ none := by
  by_contra! h
  have he (i : Fin m) (hi : tag e i = none) : e.symm i = none := by simpa [tag] using hi
  exact hab (e.symm.injective ((he a h.1).trans (he b h.2).symm))

end A60.Triples
end

noncomputable section
namespace A60.Triples
open Finset Words Words.Table Multiplier
variable {m t N : ℕ} {S : AddSubgroup ℝ} {e : Layout m t} {w : Fin m → Tone N S}

theorem off_congr {f g : Fin t → Fin t → ℚ} (h : ∀ i j, i ≠ j → f i j = g i j) :
    off f = off g := by
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl fun j hj => h i j (mem_erase.mp hj).1.symm

theorem mass (hr : Covers w (relations e) true) (hm : m = 3*t+1) :
    (oddSeed w).asRecipe.coeff 0 = oddMass m + massAdj t := by
  have h := hr.odd (Tone.zero N S) 0 (by simp [Tone.zero]) (by simp) (by simp [Accept])
  rw [sum_relations] at h
  simp only [Tone.zero,sub_zero,odd_value,charge_zero,if_true,shape_zero,
    Fintype.card_fin,zero_sub,charge_neg,rel_charge,neg_zero,shape_neg] at h
  rw [h,show oddValue m 0 = oddMass m from odd_nil _]
  congr 1
  trans off (fun _ _ : Fin t => -72*(m:ℚ)-1728)
  · apply off_congr
    intro i j hij
    rw [rel_shape e hij,odd_111111]
  · rw [off_eq,hm]
    simp [massAdj]
    ring

theorem diff_coeff (e : Layout m t) (hm : m = 3*t+1) {a b : Fin m} (h : a ≠ b) :
    (∑ r ∈ relations e, oddOp delta (unit a - unit b - r)) =
      -oddScale m + extra (tag e a) (tag e b) := by
  rw [sum_relations]
  simp only [odd_value,charge_sub,charge_unit,rel_charge,sub_zero,sub_self,if_true,
    Fintype.card_fin,shape_diff h,odd_11]
  rw [← sum_flags t _ _ (has_tag e h)]
  congr 1
  · unfold oddScale
    ring
  · apply off_congr
    intro i j hij
    rw [shift_shape e h hij, shifted_value _ _ _ _ hij]
    simp [hm]

theorem sum_coeff (e : Layout m t) {v : V (Fin m)} (hc : charge v ≠ 0) :
    (∑ r ∈ relations e, oddOp delta (v-r)) = 0 := by
  rw [sum_relations]
  simp [odd_value,rel_charge,hc,off]

def penalty (d : ℚ) (a b : Option (Fin t)) := |extra a b - d|

def lower (f : Fin m → Fin m → ℚ) (p : Test m 0) : ℚ :=
  if h : p.2.val < p.1.val then f p.1 ⟨p.2.val,by omega⟩ else 0

theorem test_error (hr : Covers w (relations e) true) (hm : m = 3*t+1)
    (hn : 0 < N) (d : ℚ) (p : Test m 0) :
    |(oddSeed w).asRecipe.coeff (request w p).packet -
        N*(oddScale m-d) * requested (Checks.goal N) 0 0 p| =
      lower (fun i j => penalty d (tag e i) (tag e j)) p := by
  have hN : (N:ℚ) ≠ 0 := by positivity
  rw [hr.odd _ _ (freq_test w p).symm (test_size p).1 (odd_test p).1,(odd_test p).2.2]
  unfold lower testVec
  by_cases h : p.2.val < p.1.val
  · rw [dif_pos h,dif_pos h,if_pos (by simp),diff_coeff e hm (Fin.ne_of_val_ne (by dsimp;omega))]
    unfold penalty Checks.goal
    congr 1
    field_simp
    ring
  · rw [dif_neg h,dif_neg h,dif_pos (show p.2.val ≤ 2*p.1.val by omega)]
    rw [sum_coeff e (by simp),if_neg (by simp),mul_zero,sub_zero,abs_zero]

end A60.Triples
end

noncomputable section
namespace A60.Triples
open Finset Words Words.Table Multiplier
variable {m t N : ℕ} {S : AddSubgroup ℝ} {e : Layout m t} {w : Fin m → Tone N S}

theorem lower_row (f : Fin m → Fin m → ℚ) (i : Fin m) :
    (∑ k : Fin (2*i.val+1+0), lower f ⟨i,k⟩) =
      ∑ j : Fin m, if j < i then f i j else 0 := by
  let g (x : ℕ) := if h : x < i.val then f i ⟨x,by omega⟩ else 0
  have hg (r : ℕ) (hr : i.val ≤ r) :
      (∑ k : Fin r, g k.val) = ∑ k ∈ range i.val, g k := by
    rw [Fin.sum_univ_eq_sum_range]
    symm
    apply sum_subset (range_mono hr)
    intro k _ hk
    exact dif_neg (by simpa only [mem_range] using hk)
  refine (hg _ (by omega : i.val ≤ 2*i.val+1+0)).trans ((hg m (by omega)).symm.trans ?_)
  apply sum_congr rfl
  intro j _
  by_cases hj : j.val < i.val
  · rw [if_pos (show j < i from hj),show g j.val = _ from dif_pos hj]
  · rw [if_neg (show ¬j < i from hj),show g j.val = _ from dif_neg hj]

theorem lower_total (f : Fin m → Fin m → ℚ) (hs : ∀ i j, f i j = f j i) :
    (∑ p : Test m 0, 2 * lower f p) = off f := by
  rw [← mul_sum,Fintype.sum_sigma]
  simp only [lower_row]
  rw [two_mul, sum_comm (f := fun i j => if j < i then f i j else 0)]
  conv_lhs =>
    rhs
    rw [sum_comm]
  rw [← sum_add_distrib,off_eq,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have hi : f i i = ∑ j : Fin m, if j = i then f i j else 0 := by simp
  rw [← sum_add_distrib,hi]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h|h|h
  · simp [h,not_lt.mpr h.le,Ne.symm h.ne,hs i j]
  · subst j; simp
  · simp [h,not_lt.mpr h.le,h.ne,hs i j]

end A60.Triples
end

noncomputable section
namespace A60.Triples
open Finset Words Words.Table Multiplier
variable {m t N : ℕ} {S : AddSubgroup ℝ} {e : Layout m t} {w : Fin m → Tone N S}

theorem penalty_symm (d : ℚ) (a b : Option (Fin t)) : penalty d a b = penalty d b a := by
  unfold penalty extra
  by_cases h : a = b
  · simp [h]
  · simp [h,Ne.symm h,or_comm]

theorem tag_off (e : Layout m t) (f : Option (Fin t) → Option (Fin t) → ℚ) :
    (off fun i j => f (tag e i) (tag e j)) =
    (∑ i, (f (tag e i) none + 3*(∑ x, f (tag e i) (some x)))) -
    ∑ i, f (tag e i) (tag e i) := by
  rw [off_eq]
  congr 1
  apply sum_congr rfl
  intro i _
  simpa only [nsmul_eq_mul,Nat.cast_ofNat] using sum_tags e (f (tag e i))

theorem penalty_total (e : Layout m t) (d : ℚ) :
    (off fun i j => penalty d (tag e i) (tag e j)) =
    6*t*(|same t-d|+|edge t-d|) + 9*t*((t:ℚ)-1)*|across t-d| := by
  rw [tag_off e (penalty d),sum_tags e (fun i => penalty d i none + 3*(∑ x, penalty d i (some x))),
    sum_tags e (fun i => penalty d i i)]
  have he (x : Fin t) : (∑ y : Fin t, penalty d (some x) (some y)) =
      |same t - d| + ((t:ℚ)-1)*|across t-d| := by
    have hx (y : Fin t) : penalty d (some x) (some y) =
        (if y = x then |same t-d| - |across t-d| else 0) + |across t-d| := by
      by_cases h : y = x
      · simp [penalty,extra,h]
      · simp [penalty,extra,h,Ne.symm h]
    simp only [hx,sum_add_distrib,sum_ite_eq',mem_univ,if_true,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  simp only [he]
  simp [penalty,extra,nsmul_eq_mul]
  ring

def offset (t : ℕ) : ℚ := if t = 1 then 0 else across t

theorem reserve (t : ℕ) (ht : t = 1 ∨ 4 ≤ t) :
    let n : ℚ := 3*t+1
    let d := offset t
    0 < oddScale n-d ∧ oddMass n + massAdj t +
      (6*t*(|same t-d|+|edge t-d|) + 9*t*((t:ℚ)-1)*|across t-d|) < 2*n*(oddScale n-d) := by
  rcases ht with rfl|ht
  · norm_num [offset,oddScale,oddMass,massAdj,same,edge,across]
  simp only [offset,if_neg (show t ≠ 1 by omega),sub_self,abs_zero,mul_zero,add_zero]
  obtain ⟨x,hx,he⟩ := exists_nonneg_add_of_le (show (4:ℚ) ≤ t by exact_mod_cast ht)
  rw [← he]
  have ha : same (4+x) - across (4+x) ≤ 0 := by
    apply neg_nonneg.mp
    unfold same across
    ring_nf
    positivity
  have hb : edge (4+x) - across (4+x) ≤ 0 := by
    apply neg_nonneg.mp
    unfold edge across
    ring_nf
    positivity
  rw [abs_of_nonpos ha, abs_of_nonpos hb]
  unfold oddScale oddMass massAdj same edge across
  refine ⟨?_,sub_pos.mp ?_⟩ <;> ring_nf <;> positivity

end A60.Triples
end

noncomputable section
namespace A60.Triples
open Finset Words Words.Table Multiplier
variable {m t N : ℕ} {S : AddSubgroup ℝ} {e : Layout m t} {w : Fin m → Tone N S}

theorem Pure.checks (h : Pure e w) (hm : m = 3*t+1) (hn : N = 2*m) (ht : t = 1 ∨ 4 ≤ t) :
    RationalChecks (request w : Test m 0 → _) (requested (Checks.goal N) 0 0)
      (oddSeed w).asRecipe ((N:ℚ)*(oddScale m-offset t)) := by
  obtain ⟨hp,hs⟩ := reserve t ht
  have hm' : (m:ℚ) = 3*t+1 := by exact_mod_cast hm
  have hn' : (N:ℚ) = 2*m := by exact_mod_cast hn
  apply h.four.checks (by decide) _ _ _ (mul_pos (by exact_mod_cast (show 0 < N by omega)) (by
    rw [hm']; exact hp))
  simp only [test_error h.covers hm (by omega : 0 < N)]
  rw [mass h.covers hm,lower_total (fun i j => penalty (offset t) (tag e i) (tag e j))
    (fun i j => penalty_symm _ _ _),penalty_total,hn',hm']
  exact hs

theorem pure_valid (e : Layout (N/2) t) (hn : N = 6*t+2) (ht : t = 1 ∨ 4 ≤ t)
    (h : Pure e (Checks.oddList N)) (h33 : N ≠ 32) : Checks.Valid N := by
  rw [Checks.Valid,dif_neg (by omega)]
  unfold Checks.Odd Checks.oddWeight
  rw [if_neg (by omega),dif_neg h33]
  exact ⟨_,h.checks (by omega) (by omega) ht⟩

end A60.Triples
end
