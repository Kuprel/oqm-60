import A60.Pinned

/-! The nonzero common evaluation of a reflected prime grid. -/

noncomputable section
namespace A60.Census
open Finset Grid Polynomial

variable {n p m k i j : ℕ} {z : ℂ} {a b : Row} {sym : Bool}

theorem star_pow_eq (hn : 0 < n) (hz : IsPrimitiveRoot z n) (hi : i ≤ n) :
    star (z^i) = z^(n-i) := by
  have hnorm : ‖z‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg z) zero_le_one hn.ne').mp
    rw [← norm_pow,hz.pow_eq_one,norm_one,one_pow]
  have h : z*star z = 1 := by
    simpa [Complex.star_def,Complex.normSq_eq_norm_sq,hnorm] using Complex.mul_conj z
  apply mul_left_cancel₀ (pow_ne_zero i (hz.ne_zero hn.ne'))
  rw [star_pow,← mul_pow,h,one_pow,← pow_add,Nat.add_sub_of_le hi,hz.pow_eq_one]

theorem Reflect.value (ha : Reflect n sym a) (hn : Odd n) (hz : IsPrimitiveRoot z n) :
    star (aeval z (row n a)) =
      if sym then aeval z (row n a) else -aeval z (row n a) := by
  obtain ⟨t,rfl⟩ := hn
  rw [row_value,Words.sum_odd_range,ha.1,Int.cast_zero,zero_mul,zero_add,star_sum]
  have ht (i : Fin t) :
      a (2*t-i.val) = turn sym (a (i.val+1)) := by
    rw [show 2*t-i.val = 2*t+1-(i.val+1) by omega,ha.2 _ (by omega) (by omega)]
  cases sym
  · rw [if_neg (by decide : false ≠ true),← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [star_add,star_mul,star_mul,star_intCast,star_intCast,
      star_pow_eq (by omega) hz (by omega),star_pow_eq (by omega) hz (by omega),
      show 2*t+1-(i.val+1) = 2*t-i.val by omega,show 2*t+1-(2*t-i.val) = i.val+1 by omega,
      ht i]
    simp [turn]
    ring
  · rw [if_pos rfl]
    apply sum_congr rfl
    intro i _
    rw [star_add,star_mul,star_mul,star_intCast,star_intCast,
      star_pow_eq (by omega) hz (by omega),star_pow_eq (by omega) hz (by omega),
      show 2*t+1-(i.val+1) = 2*t-i.val by omega,show 2*t+1-(2*t-i.val) = i.val+1 by omega,
      ht i]
    simp [turn,add_comm,mul_comm]

def Same (p m : ℕ) (z : ℂ) (a : Row) (s : ℤ) :=
  ∀ i, i < p → aeval (z^p) (row m (slices p m m a i)) = s

theorem exceptional (d : Cut p m m) (hl : 11 ≤ p) (hz : IsPrimitiveRoot z (p*m))
    (ha : (folded (p*m) z sym).ok a) (hw : weight (p*m) a ≤ 20)
    (hn : ¬Splits p m m z a) :
    sym = true ∧ ∃ s ∈ signs, Same p m z a s := by
  let y := aeval (z^p) (row m (slices p m m a 0))
  have he := (eval_slices d.prime.pos d.pos d.cop hz a).symm.trans ha.2
  have hr := (slice_iff d.prime d.pos d.cop hz (fun i => row m (slices p m m a i))).mp he
  have hy : y ≠ 0 := fun h => hn (fun i hi => (hr i hi).trans h)
  have hstar : star y = if sym then y else -y :=
    (Reflect.center ha.1 d.prime.pos d.pos m).value d.inner
      (hz.pow (Nat.mul_pos d.prime.pos d.pos) rfl)
  rw [weight_slices d.prime.pos d.pos d.cop] at hw
  obtain ⟨hv,hs⟩ := folded_large d.prime hl d.pos d.inner d.cop hz _ hw he y rfl hy
    (by split at hstar <;> tauto)
  constructor
  · by_contra hh
    rw [if_neg hh,hs] at hstar
    exact hy (by linear_combination hstar / 2)
  rcases hv with h|h
  · exact ⟨1,by decide,fun i hi => (hr i hi).trans (h.trans Int.cast_one.symm)⟩
  · refine ⟨-1,by decide,fun i hi => (hr i hi).trans ?_⟩
    simpa using h

end A60.Census
end

noncomputable section
namespace A60.Census
open Finset Grid Polynomial

variable {n p m k i j : ℕ} {z : ℂ} {a b : Row} {sym : Bool} {s : ℤ}

def shift (s : ℤ) (a : Row) (i : ℕ) := a i - if i = 0 then s else 0

theorem shift_value (hm : 0 < m) (he : aeval z (row m a) = s) :
    vanishes m z (shift s a) := by
  rw [vanishes,row_value]
  rw [row_value] at he
  simp only [shift,Int.cast_sub,sub_mul,sum_sub_distrib,he]
  simp [ite_mul,hm]

theorem shift_weight (hm : 0 < m) (s : ℤ) (a : Row) :
    weight m (shift s a) + (a 0).natAbs = weight m a + (a 0-s).natAbs := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [weight,weight,sum_range_succ',sum_range_succ']
  simp [shift,add_right_comm]

theorem shift_read (h : readRow m (shift s a) = readRow m (shift s b)) :
    readRow m a = readRow m b := by
  apply read_eq.mpr
  intro i hi
  have hh := read_eq.mp h i hi
  unfold shift at hh
  omega

theorem shift_small (h : Small m (shift s a)) (h0 : (a 0).natAbs ≤ 1) : Small m a := by
  intro i hi
  by_cases he : i = 0
  · subst i;exact h0
  simpa [shift,he] using h i hi

theorem value_weight (he : aeval z (row m a) = s) (hs : s ∈ signs) : 1 ≤ weight m a := by
  by_contra! h
  rw [weight_zero _ (by omega),map_zero] at he
  rcases (signs_mem _).mp hs with rfl|rfl <;> norm_num at he

theorem outer_data (hm : 0 < m) (o : Fits (ordinary m z) (plain m)) (hs : s ∈ signs)
    (he : aeval z (row m a) = s) (hw : weight m a ≤ 4) :
    Small m a ∧ ((weight m a = 1 ∧ weight m (shift s a) = 0) ∨
      (weight m a = 4 ∧ a 0 = 0 ∧ Point m z (shift s a))) := by
  have hv := shift_value hm he
  have hh := shift_weight hm s a
  have h₁ := (signs_mem s).mp hs
  have hu : weight m (shift s a) ≤ 5 := by omega
  have hsmall : Small m (shift s a) := o.units _ hv (hu.trans_lt (by decide))
  have ht := hsmall 0 hm
  simp [shift] at ht
  have hgap : weight m (shift s a) = 0 ∨ weight m (shift s a) = 5 ∨
      7 ≤ weight m (shift s a) := o.gap _ hv (hu.trans (by decide))
  by_cases h0 : weight m (shift s a) = 0
  · have hz := zero_entry h0 0 hm
    simp [shift] at hz
    exact ⟨shift_small hsmall (by omega),Or.inl ⟨by omega,h0⟩⟩
  have h5 : weight m (shift s a) = 5 := by omega
  have hzero : a 0 = 0 := by omega
  refine ⟨shift_small hsmall (by omega),Or.inr ⟨by omega,by omega,hv,?_,?_,by omega,
    fun _ => by omega⟩⟩
  · simp [shift];omega
  · rw [h5];decide

theorem outer_read (hm : 0 < m) (o : Fits (ordinary m z) (plain m)) (h : Pinned m z)
    (hs : s ∈ signs) (he : aeval z (row m a) = s) (hf : aeval z (row m b) = s)
    (hw : weight m a ≤ 4) (hw' : weight m a = weight m b) : readRow m a = readRow m b := by
  have hx := (outer_data hm o hs he hw).2
  have hy := (outer_data hm o hs hf (hw'.symm.trans_le hw)).2
  apply shift_read (s:=s)
  rcases hx with ⟨h₁,hx⟩|⟨h₁,h₀,hx⟩ <;> rcases hy with ⟨h₂,hy⟩|⟨h₂,h₀',hy⟩
  · exact zeros hx hy
  · omega
  · omega
  apply h.fixed _ hx _ hy
  · have h₃ := shift_weight hm s a
    have h₄ := shift_weight hm s b
    rw [h₀] at h₃
    rw [h₀'] at h₄
    omega
  · simp [shift,h₀,h₀']

end A60.Census
end

noncomputable section
namespace A60.Census
open Finset Grid Polynomial

variable {n p m k i j : ℕ} {z : ℂ} {a b : Row} {sym : Bool} {s : ℤ}

theorem central_value (hm : 0 < m) (hn : 11 ∣ m → weight m a ≤ 8)
    (hs : s ∈ signs) (he : aeval z (row m a) = s)
    (ha : Reflect m true a) (ho : Odd m) (hw : weight m a ≤ 10) :
    Point m z (shift s a) ∧ weight m (shift s a) = weight m a + 1 := by
  have h₁ := (signs_mem s).mp hs
  have hh := shift_weight hm s a
  rw [ha.1] at hh
  have ht : weight m (shift s a) = weight m a + 1 := by omega
  refine ⟨⟨shift_value hm he,?_,?_,by omega,fun h => by have := hn h;omega⟩,ht⟩
  · simp [shift,ha.1];omega
  · exact ⟨weight m a/2,ht.trans (by have := ha.even ho;omega)⟩

theorem outer_sum {l : ℕ} (f : ℕ → ℕ) (h : ∀ i, i < l → 1 ≤ f i) :
    l ≤ (∑ i ∈ range l, f i) ∧
    ∀ i, i < l → f i + l ≤ (∑ j ∈ range l, f j) + 1 := by
  have ht (t : Finset ℕ) (hs : t ⊆ range l) : t.card ≤ ∑ i ∈ t, f i := by
    simpa using sum_le_sum (s:=t) (f:=fun _ => 1) (g:=f)
      (fun i hi => h i (mem_range.mp (hs hi)))
  refine ⟨by simpa using ht (range l) Subset.rfl,?_⟩
  intro i hi
  have hh := mem_range.mpr hi
  have he := sum_erase_add (range l) f hh
  have hlo := ht _ (erase_subset i (range l))
  rw [card_erase_of_mem hh,card_range] at hlo
  omega

def token (r i : ℕ) := if i+1 = r then 4 else 1

theorem outer_choices {p c w : ℕ} (f : ℕ → ℕ)
    (hp : p.Prime) (hl : 11 ≤ p) (hc : c = 2 ∨ c = 3)
    (hw : w = c + ∑ i ∈ range (p/2), f i) (hle : w ≤ 10)
    (hf : ∀ i, i < p/2 → f i = 1 ∨ f i = 4) :
    (p = 11 ∨ p = 13 ∨ p = 17) ∧ 7 ≤ w ∧
    ∃ r < (if w = 10 then 6 else 1), (c = (if r = 0 then w-p/2 else 2)) ∧
      ∀ i, i < p/2 → f i = token r i := by
  have he := outer_sum (l:=p/2) f (fun i hi => by have := hf i hi;omega)
  have hu : p ≤ 17 := by omega
  have ht : p = 11 ∨ p = 13 ∨ p = 17 := by
    interval_cases p <;> first | omega | norm_num at hp
  refine ⟨ht,by omega,?_⟩
  by_cases hh : ∀ i, i < p/2 → f i = 1
  · have hh' : (∑ i ∈ range (p/2), f i) = p/2 := by
      rw [sum_congr rfl (g:=fun _ => 1) (fun i hi => hh i (mem_range.mp hi))]
      simp
    exact ⟨0,by split <;> omega,by simp;omega,fun i hi => by simp [token,hh i hi]⟩
  push Not at hh
  obtain ⟨i,hi,hne⟩ := hh
  have hi4 := (hf i hi).resolve_left hne
  have hh := he.2 i hi
  have hwi : w = 10 := by omega
  refine ⟨i+1,by rw [if_pos hwi];omega,by simp;omega,?_⟩
  intro j hj
  by_cases hj' : j = i
  · subst j;simp [token,hi4]
  rw [token,if_neg (by omega)]
  have hsum := sum_erase_add (range (p/2)) f (mem_range.mpr hi)
  have hh' := sum_erase_add ((range (p/2)).erase i) f
    (mem_erase.mpr ⟨hj',mem_range.mpr hj⟩)
  have hpos : 1 ≤ ∑ x ∈ ((range (p/2)).erase i).erase j, f x := by
    have hy := sum_le_sum (s:=((range (p/2)).erase i).erase j) (f:=fun _ => 1) (g:=f)
      (fun x h => by have := hf x (mem_range.mp (mem_erase.mp (mem_erase.mp h).2).2);omega)
    rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem
      (mem_erase.mpr ⟨hj',mem_range.mpr hj⟩),card_erase_of_mem (mem_range.mpr hi),card_range] at hy
    omega
  have := hf j hj
  omega

end A60.Census
end

noncomputable section
namespace A60.Census
open Finset Grid Polynomial

variable {n p m k i j : ℕ} {z : ℂ} {a b : Row} {sym : Bool} {s : ℤ}

structure Code (p m : ℕ) (z : ℂ) (a : Row) (w : ℕ) (s : ℤ) (r : ℕ) : Prop where
  same : Same p m z a s
  center : Point m (z^p) (shift s (slices p m m a 0))
  cost : weight m (shift s (slices p m m a 0)) =
    2*(if r = 0 then w-p/2 else 2)+1
  entries : ∀ i, i < p/2 → weight m (slices p m m a (i+1)) = token r i

structure LargeCut (p m : ℕ) (z : ℂ) : Prop where
  cut : Cut p m m
  large : 11 ≤ p
  root : IsPrimitiveRoot z (p*m)
  rows : Fits (ordinary m (z^p)) (plain m)
  pins : Pinned m (z^p)

namespace LargeCut
variable (d : LargeCut p m z)
include d

theorem classify (ha : (folded (p*m) z sym).ok a) (hw : weight (p*m) a ≤ 20)
    (hn : ¬Splits p m m z a) :
    sym = true ∧ (p = 11 ∨ p = 13 ∨ p = 17) ∧ 7 ≤ weight (p*m) a / 2 ∧
      Small (p*m) a ∧ ∃ s ∈ signs, ∃ r < (if weight (p*m) a / 2 = 10 then 6 else 1),
        Code p m z a (weight (p*m) a / 2) s r := by
  obtain ⟨rfl,s,hs,he⟩ := exceptional d.cut d.large d.root ha hw hn
  let b := slices p m m a
  let f := fun i => weight m (b (i+1))
  let c := weight m (b 0) / 2
  have hp := d.large
  have hc : Reflect m true (b 0) := Reflect.center ha.1 d.cut.prime.pos d.cut.pos m
  have hc' := hc.even d.cut.inner
  have hv : weight (p*m) a = weight m (b 0) + 2 * ∑ i ∈ range (p/2), f i :=
    d.cut.weight_split ha.1
  have ht := outer_sum (l:=p/2) f
    (fun i hi => value_weight (he (i+1) (by omega)) hs)
  have hh : 11 ∣ m → weight m (b 0) ≤ 8 := by
    intro hd
    have hne : p ≠ 11 := by
      rintro rfl
      exact (by decide : (11:ℕ) ≠ 1) (d.cut.cop.eq_one_of_dvd hd)
    omega
  obtain ⟨hbase,hwt⟩ := central_value d.cut.pos hh hs
    (he 0 d.cut.prime.pos) hc d.cut.inner (by omega)
  have hc2 : c = 2 ∨ c = 3 := by
    have hshape := d.pins.shape _ hbase
    unfold c
    omega
  have hf (i) (hi : i < p/2) : f i ≤ 4 := by
    have := ht.2 i hi
    unfold c at hc2
    omega
  have hm (i) (hi : i < p/2) := outer_data d.cut.pos d.rows hs (he (i+1) (by omega)) (hf i hi)
  have hch := outer_choices (w:=weight (p*m) a/2) f d.cut.prime hp hc2
    (by unfold c;omega) (by omega)
    (fun i hi => (hm i hi).2.imp And.left And.left)
  obtain ⟨hl,hw',r,hr,heq,hdata⟩ := hch
  refine ⟨rfl,hl,hw',?_,s,hs,r,hr,he,hbase,?_,hdata⟩
  · apply d.cut.small ha.1
    · exact shift_small (d.pins.units d.rows hbase) (by change (b 0 0).natAbs ≤ 1;rw [hc.1];decide)
    · exact fun i hi => (hm i hi).1
  · rw [← heq]
    exact hwt.trans (congrArg (· + 1) hc')

theorem unique {w r : ℕ} (ha : Reflect (p*m) sym a) (hb : Reflect (p*m) sym b)
    (hs : s ∈ signs) (hx : Code p m z a w s r) (hy : Code p m z b w s r) :
    readRow (p*m) a = readRow (p*m) b := by
  apply d.cut.recover ha hb
  · apply shift_read (s:=s)
    apply d.pins.fixed _ hx.center _ hy.center (hx.cost.trans hy.cost.symm)
    rw [shift,shift,(ha.center d.cut.prime.pos d.cut.pos m).1,
      (hb.center d.cut.prime.pos d.cut.pos m).1]
  · intro i hi
    have hp := d.large
    exact outer_read d.cut.pos d.rows d.pins hs (hx.same (i+1) (by omega))
      (hy.same (i+1) (by omega)) (by rw [hx.entries i hi,token];split <;> decide)
      ((hx.entries i hi).trans (hy.entries i hi).symm)

end LargeCut

end A60.Census
end

noncomputable section
namespace A60.Census
open Finset Grid Polynomial

variable {n p m k i j : ℕ} {z : ℂ} {a b : Row} {sym : Bool} {s : ℤ}

def extra (p k : ℕ) (sym : Bool) : ℚ :=
  if sym = true ∧ (p = 11 ∨ p = 13 ∨ p = 17) ∧ 7 ≤ k then
    (if k = 10 then 12 else 2) else 0

theorem room (hc : p.Coprime m) (sym : Bool) (hk : k ≤ 10) :
    (budget p m sym).limit k + extra p k sym ≤ (allowance (p*m) sym).limit k := by
  have h₀ := rank_mono (dvd_mul_left m p)
  unfold extra
  split
  · rename_i h
    obtain ⟨rfl,hp,hl⟩ := h
    have ht := rank_raise hc hp
    interval_cases k <;> norm_num [budget,allowance,permit,Size.limit] <;> linarith
  · rw [add_zero]
    exact permit_mono _ h₀ _

theorem LargeCut.cap (d : LargeCut p m z) (sym : Bool) (k : ℕ) (hk : k ≤ 10) :
    Cap (fun a => (folded (p*m) z sym).level k a ∧ ¬Splits p m m z a)
      (readRow (p*m)) (extra p k sym) := by
  have h (a) (ha : (folded (p*m) z sym).level k a) (hn : ¬Splits p m m z a) :
      (sym = true ∧ (p = 11 ∨ p = 13 ∨ p = 17) ∧ 7 ≤ k) ∧
      ∃ s ∈ signs, ∃ r < (if k = 10 then 6 else 1), Code p m z a k s r := by
    have hv : weight (p*m) a / 2 = k := ha.2
    have hw := Reflect.even ha.1.1 (d.cut.odd.mul d.cut.inner)
    have hh := d.classify ha.1 (by omega) hn
    rw [hv] at hh
    exact ⟨⟨hh.1,hh.2.1,hh.2.2.1⟩,hh.2.2.2.2⟩
  unfold extra
  split
  · apply Cap.witness (signs ×ˢ range (if k = 10 then 6 else 1)) _
      (fun a i => Code p m z a k i.1 i.2)
    · rintro a ⟨ha,hn⟩
      obtain ⟨s,hs,r,hr,hc⟩ := (h _ ha hn).2
      exact ⟨(s,r),mem_product.mpr ⟨hs,mem_range.mpr hr⟩,hc⟩
    · intro i hi a ha hx b hb hy
      exact d.unique ha.1.1.1 hb.1.1.1 (mem_product.mp hi).1 hx hy
    · split_ifs <;> norm_num [signs]
  · rename_i hne
    exact Cap.empty (fun a ha => hne (h a ha.1 ha.2).1) le_rfl

theorem folded_zero (ho : Odd n) (ha : (folded n z sym).level 0 a)
    (hb : (folded n z sym).level 0 b) : readRow n a = readRow n b := by
  apply zeros
  · rw [Reflect.even ha.1.1 ho,show weight n a / 2 = 0 from ha.2,mul_zero]
  · rw [Reflect.even hb.1.1 ho,show weight n b / 2 = 0 from hb.2,mul_zero]

theorem LargeCut.combine (d : LargeCut p m z)
    (h : Fits (folded m (z^p) sym) (allowance m sym)) :
    Fits (folded (p*m) z sym) (allowance (p*m) sym) := by
  have g := d.cut.split_fits h d.rows
  have ho := d.cut.odd.mul d.cut.inner
  constructor
  · exact fun _ ha _ hb => folded_zero ho ha hb
  · intro a ha hw
    by_cases hs : Splits p m m z a
    · exact g.gap a ⟨ha,hs⟩ hw
    change weight (p*m) a / 2 ≤ 10 at hw
    have := Reflect.even ha.1 ho
    exact Or.inr (Or.inr (d.classify ha (by omega) hs).2.2.1)
  · intro a ha hw
    by_cases hs : Splits p m m z a
    · exact g.units a ⟨ha,hs⟩ hw
    change weight (p*m) a / 2 < 10 at hw
    exact (d.classify ha (by omega) hs).2.2.2.1
  · intro k hk hk'
    refine ((g.count k hk hk').union (d.cap sym k hk')).mono ?_ (room d.cut.cop sym hk')
    intro a ha
    by_cases hs : Splits p m m z a
    · exact Or.inl ⟨⟨ha.1,hs⟩,ha.2⟩
    exact Or.inr ⟨ha,hs⟩

end A60.Census
end

noncomputable section
namespace A60.Census
open Finset Grid Polynomial

variable {n p m k i j : ℕ} {z : ℂ} {a b : Row} {sym : Bool} {s : ℤ}

theorem repeat_grid (hp : p.Prime) (hop : Odd p) (hm : 0 < m) (hom : Odd m)
    (hd : p ∣ m) (hz : IsPrimitiveRoot z (p*m))
    (o : Fits (ordinary m (z^p)) (plain m))
    (h : Fits (folded m (z^p) sym) (allowance m sym)) :
    Fits (folded (p*m) z sym) (allowance (p*m) sym) := by
  have d : Cut p m 1 := ⟨hp,hop,hm,hom,Nat.coprime_one_right p,Or.inr rfl⟩
  have g := d.split_fits h o
  have hs (a) (ha : (folded (p*m) z sym).ok a) :
      ((folded (p*m) z sym).keep (Splits p m 1 z)).ok a :=
    ⟨ha,repeated_eval hp hm hd hz _ ha.2⟩
  constructor
  · exact fun _ ha _ hb => folded_zero (hop.mul hom) ha hb
  · exact fun a ha => g.gap a (hs a ha)
  · exact fun a ha => g.units a (hs a ha)
  · exact fun k hk hk' => (g.count k hk hk').mono
      (fun a ha => ⟨hs _ ha.1,ha.2⟩) (permit_mono _ (rank_mono (dvd_mul_left m p)) k)

theorem blank_folded (hn : Odd n) (sym : Bool)
    (h : ∀ a, (folded n z sym).ok a → weight n a = 0) :
    Fits (folded n z sym) (allowance n sym) := by
  constructor
  · exact fun _ ha _ hb => folded_zero hn ha hb
  · intro a ha _
    exact Or.inl (by change weight n a/2 = 0;rw [h a ha])
  · intro a ha _ i hi
    rw [zero_entry (h a ha) i hi];decide
  · intro k hk _
    apply Cap.empty
    · rintro a ⟨ha,hw⟩
      change weight n a / 2 = k at hw
      rw [h a ha] at hw
      omega
    · have ht := (rank_bounds n).1
      simp only [Size.limit,allowance,permit]
      split_ifs <;> positivity

theorem folded_prime (hp : p = 5 ∨ p = 7) (hz : IsPrimitiveRoot z p) (sym : Bool) :
    Fits (folded p z sym) (allowance p sym) := by
  apply blank_folded (by rcases hp with rfl|rfl <;> decide)
  rintro a ⟨ha,he⟩
  have hh : aeval z (row p a) = aeval z (row p (fun _ => 0)) := by
    rw [show aeval z (row p a) = 0 from he];simp [row_value]
  have h := (prime_row_iff (by rcases hp with rfl|rfl <;> decide) hz _ _).mp hh
  simp only [ha.1,sub_zero] at h
  exact sum_eq_zero (fun i hi => by rw [h i (mem_range.mp hi)];decide)

theorem folded_induction (h35 : ∀ {z : ℂ}, IsPrimitiveRoot z 35 → ∀ sym,
    Fits (folded 35 z sym) (allowance 35 sym)) (hn : 0 < n) (h₂ : ¬2 ∣ n) (h₃ : ¬3 ∣ n)
    (hz : IsPrimitiveRoot z n) (sym : Bool) :
    Fits (folded n z sym) (allowance n sym) := by
  induction n using Nat.strong_induction_on generalizing z with
  | h n ih =>
    rcases cases_odd hn h₂ h₃ with (rfl|rfl|rfl|rfl)|⟨p,hp,hd,h⟩
    · apply blank_folded (by decide)
      intro a ha
      simp [weight,ha.1.1]
    · exact folded_prime (Or.inl rfl) hz sym
    · exact folded_prime (Or.inr rfl) hz sym
    · exact h35 hz sym
    have hm := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
    have he := Nat.mul_div_cancel' hd
    have hz' : IsPrimitiveRoot z (p*(n/p)) := by rwa [he]
    have hr : IsPrimitiveRoot (z^p) (n/p) := hz'.pow (Nat.mul_pos hp.pos hm) rfl
    have h2 : ¬2 ∣ n/p := fun h => h₂ (dvd_trans h (Nat.div_dvd_of_dvd hd))
    have h3 : ¬3 ∣ n/p := fun h => h₃ (dvd_trans h (Nat.div_dvd_of_dvd hd))
    have ho : Odd p := Nat.odd_iff.mpr (by have : ¬2 ∣ p := fun h => h₂ (dvd_trans h hd);omega)
    have hom : Odd (n/p) := Nat.odd_iff.mpr (by omega)
    have hi := ih (n/p) (Nat.div_lt_self hn hp.one_lt) hm h2 h3 hr
    have o := ordinary_odd hm h2 h3 hr
    suffices hh : Fits (folded (p*(n/p)) z sym) (allowance (p*(n/p)) sym) by rwa [he] at hh
    by_cases ht : p ∣ n/p
    · exact repeat_grid hp ho hm hom ht hz' o hi
    have d : LargeCut p (n/p) z :=
      ⟨⟨hp,ho,hm,hom,hp.coprime_iff_not_dvd.mpr ht,Or.inl rfl⟩,h.resolve_right ht,
        hz',o,pinned_odd hm h2 h3 hr⟩
    exact d.combine hi

end A60.Census
end
