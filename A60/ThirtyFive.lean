import A60.OddLines
import A60.SmallGrid

/-! The folded symmetric grid for the first modulus with both small primes. -/

noncomputable section
namespace A60.ThirtyFive
open Words Triples OddLines Finset

abbrev Axes := ℤ × ℤ × ℤ × ℤ × ℤ

def form (u : Axes) : V (Fin 17) :=
  let (a,b,c,d,e) := u
  ![b+e,a+c,a+d,b+d,c,b+e,a,a+e,b+c,d,b+d,a+c,a+e,b,e,b+c,a+d]

def coords (v : V (Fin 17)) : Axes := (v 6,v 13,v 4,v 9,v 14)
def W (u : Axes) : ℕ := let (a,b,c,d,e) := u; Folded.total true 0 a b c d e
def C (u : Axes) : ℤ := let (a,b,c,d,e) := u; 7*(a+b)+5*(c+d+e)

theorem form_weight (u : Axes) : weight (form u) = W u := by
  obtain ⟨a,b,c,d,e⟩ := u
  rw [weight,← List.sum_ofFn]
  rw [show List.ofFn (fun i => (form (a,b,c,d,e) i).natAbs) =
    [(b+e).natAbs,(a+c).natAbs,(a+d).natAbs,(b+d).natAbs,(c).natAbs,(b+e).natAbs,(a).natAbs,(a+e).natAbs,(b+c).natAbs,(d).natAbs,(b+d).natAbs,(a+c).natAbs,(a+e).natAbs,(b).natAbs,(e).natAbs,(b+c).natAbs,(a+d).natAbs] from rfl]
  simp only [List.sum_cons,List.sum_nil]
  simp only [W,Folded.total,Folded.pair,if_true,add_zero]
  ac_rfl

theorem form_charge (u : Axes) : charge (form u) = C u := by
  obtain ⟨a,b,c,d,e⟩ := u
  rw [charge,← List.sum_ofFn]
  rw [show List.ofFn (form (a,b,c,d,e)) = [b+e,a+c,a+d,b+d,c,b+e,a,a+e,b+c,d,b+d,a+c,a+e,b,e,b+c,a+d] from rfl]
  simp only [List.sum_cons,List.sum_nil]
  dsimp only [C]
  ring

theorem resolve (v : V (Fin 17)) (hv : freq (Checks.oddList 34) v = 0) :
    v = form (coords v) := by
  let z := zeta 34 ^ 2
  have hr : IsPrimitiveRoot z (5*7) := (primitive_zeta 34).pow (by decide) (by decide)
  have hf : Polynomial.aeval z (Grid.row (5*7) (mirror v)) = 0 := by
    have h := odd_eval (N:=34) (by decide) v
    rw [hv,Complex.ofReal_zero] at h
    exact h
  let r := Grid.slices 5 7 7 (mirror v)
  have hx : Grid.gridEval 5 7 z r = 0 := by
    rw [Grid.eval_slices (by decide) (by decide) (by decide : Nat.Coprime 5 7) hr] at hf
    exact hf
  have he := (Grid.grid_iff (by decide) (by decide) (by decide) hr r).mp hx
  have hz : r 0 0 = 0 := rfl
  have h0 : v 0 = v 13 + v 14 := by
    have hh := he 3 (by decide) 3 (by decide)
    rw [hz,sub_zero] at hh
    exact hh
  have h1 : v 1 = v 6 + v 4 := by
    have hh := he 1 (by decide) 6 (by decide)
    rw [hz,sub_zero] at hh
    exact hh
  have h2 : v 2 = v 6 + v 9 := by
    have hh := he 4 (by decide) 2 (by decide)
    rw [hz,sub_zero] at hh
    exact hh
  have h3 : v 3 = v 13 + v 9 := by
    have hh := he 2 (by decide) 5 (by decide)
    rw [hz,sub_zero] at hh
    exact hh
  have h5 : v 5 = v 13 + v 14 := by
    have hh := he 3 (by decide) 4 (by decide)
    rw [hz,sub_zero] at hh
    exact hh
  have h7 : v 7 = v 6 + v 14 := by
    have hh := he 4 (by decide) 3 (by decide)
    rw [hz,sub_zero] at hh
    exact hh
  have h8 : v 8 = v 13 + v 4 := by
    have hh := he 2 (by decide) 6 (by decide)
    rw [hz,sub_zero] at hh
    exact hh
  have h10 : v 10 = v 13 + v 9 := by
    have hh := he 3 (by decide) 5 (by decide)
    rw [hz,sub_zero] at hh
    exact hh
  have h11 : v 11 = v 6 + v 4 := by
    have hh := he 1 (by decide) 1 (by decide)
    rw [hz,sub_zero] at hh
    exact hh
  have h12 : v 12 = v 6 + v 14 := by
    have hh := he 4 (by decide) 4 (by decide)
    rw [hz,sub_zero] at hh
    exact hh
  have h15 : v 15 = v 13 + v 4 := by
    have hh := he 3 (by decide) 6 (by decide)
    rw [hz,sub_zero] at hh
    exact hh
  have h16 : v 16 = v 6 + v 9 := by
    have hh := he 1 (by decide) 2 (by decide)
    rw [hz,sub_zero] at hh
    exact hh
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · rfl
  · exact h5
  · rfl
  · exact h7
  · exact h8
  · rfl
  · exact h10
  · exact h11
  · exact h12
  · rfl
  · rfl
  · exact h15
  · exact h16

end A60.ThirtyFive
end

noncomputable section
namespace A60.ThirtyFive
open Words Triples OddLines Finset

def entries35 (x : ℤ) : List Axes :=
  (List.range 5).flatMap fun (a : ℕ) =>
  (List.range 5).flatMap fun (b : ℕ) =>
  (List.range 7).flatMap fun (c : ℕ) =>
  (List.range 7).flatMap fun (d : ℕ) =>
  (List.range 7).flatMap fun (e : ℕ) =>
    let t : Axes := ((a:ℤ)-2,(b:ℤ)-2,(c:ℤ)-3,(d:ℤ)-3,(e:ℤ)-3)
    if C t = x ∧ 0 < W t ∧ W t ≤ 10 then [t] else []

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
theorem entry_count :
    (entries35 0).length = 6 ∧ (entries35 2).length = 7 ∧
    (entries35 0).all (fun u => W u == 10) = true ∧
    (entries35 2).all (fun u => W u == 10 ||
      (W u == 8 && (List.ofFn (form u)).all (fun y => y.natAbs ≤ 1))) = true := by
  decide +kernel

theorem complete (u : Axes) (h : 0 < W u) (hw : W u ≤ 10) :
    u ∈ entries35 (C u) := by
  obtain ⟨a,b,c,d,e⟩ := u
  have hh := Folded.axis_bounds true 0 a b c d e
  simp only [add_zero] at hh
  change Folded.total true 0 a b c d e ≤ 10 at hw
  simp only [entries35,List.mem_flatMap,List.mem_range]
  refine ⟨(a+2).toNat,by omega,(b+2).toNat,by omega,(c+3).toNat,by omega,
    (d+3).toNat,by omega,(e+3).toNat,by omega,?_⟩
  rw [show ((a+2).toNat:ℤ)-2 = a by omega,show ((b+2).toNat:ℤ)-2 = b by omega,
    show ((c+3).toNat:ℤ)-3 = c by omega,show ((d+3).toNat:ℤ)-3 = d by omega,
    show ((e+3).toNat:ℤ)-3 = e by omega,if_pos ⟨rfl,h,hw⟩]
  exact List.mem_singleton.mpr rfl

end A60.ThirtyFive
end

noncomputable section
namespace A60.ThirtyFive
open Words Triples OddLines Finset

def w : Fin 17 → Tone 34 ⊤ := Checks.oddList 34

theorem record_of {v : V (Fin 17)} (h : v ≠ 0) (hw : weight v ≤ 10) (hz : freq w v = 0) :
    coords v ∈ entries35 (charge v) := by
  have hv := resolve v hz
  have hm : W (coords v) = weight v := (form_weight _).symm.trans (congrArg weight hv.symm)
  have hc : C (coords v) = charge v := (form_charge _).symm.trans (congrArg charge hv.symm)
  rw [← hc]
  exact complete _ (by rw [hm];exact Nat.pos_of_ne_zero (mt weight_eq_zero.mp h)) (hm.le.trans hw)

theorem collection {R : Finset (V (Fin 17))} {x : ℤ}
    (hs : ∀ v ∈ R, v ≠ 0 ∧ weight v ≤ 10 ∧ freq w v = 0 ∧ charge v = x) :
    R.card ≤ (entries35 x).length ∧ ∀ v ∈ R, coords v ∈ entries35 x := by
  have h (v) (hv : v ∈ R) : coords v ∈ entries35 x := by
    obtain ⟨h,hw,hz,hc⟩ := hs v hv
    rw [← hc]
    exact record_of h hw hz
  refine ⟨(card_le_card_of_injOn coords (t:=(entries35 x).toFinset) ?_ ?_).trans
    (List.toFinset_card_le _),h⟩
  · exact fun v hv => List.mem_toFinset.mpr (h v hv)
  · intro v hv u hu hh
    exact (resolve v (hs v hv).2.2.1).trans ((congrArg form hh).trans
      (resolve u (hs u hu).2.2.1).symm)

theorem neutral_data : (neutral w).card ≤ 6 ∧ ∀ v ∈ neutral w, weight v = 10 := by
  obtain ⟨hc,h⟩ := collection (R:=neutral w) (x:=0) (fun _ hv => (mem_neutral (w:=w)).mp hv)
  rw [entry_count.1] at hc
  refine ⟨hc,fun v hv => ?_⟩
  have he := List.all_eq_true.mp entry_count.2.2.1 _ (h v hv)
  exact (congrArg weight (resolve v ((mem_neutral (w:=w)).mp hv).2.2.1)).trans
    ((form_weight _).trans (beq_iff_eq.mp he))

theorem positive_data : (atCharge w 2).card ≤ 7 ∧ ∀ v ∈ atCharge w 2, Good v := by
  have hs (v : V (Fin 17)) (hv : v ∈ atCharge w 2) : v ≠ 0 ∧ weight v ≤ 10 ∧ freq w v = 0 ∧ charge v = 2 := by
    rw [mem_atCharge] at hv
    have h := hv
    exact ⟨by rintro rfl;have := h.2.2;rw [charge_zero] at this;omega,h⟩
  obtain ⟨hc,h⟩ := collection hs
  rw [entry_count.2.1] at hc
  refine ⟨hc,fun v hv => ?_⟩
  have he := List.all_eq_true.mp entry_count.2.2.2 _ (h v hv)
  rw [resolve v (hs v hv).2.2.1]
  unfold Good
  rw [form_weight]
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at he
  exact he.imp_right fun hh => ⟨hh.1,fun i => hh.2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)⟩

end A60.ThirtyFive
end

noncomputable section
namespace A60.ThirtyFive
open Words Triples OddLines Finset

theorem four : FreeFour w 0 := by
  intro v hw _ hz
  apply weight_eq_zero.mp
  have h : weight v = W (coords v) :=
    (congrArg weight (resolve v hz)).trans (form_weight _)
  rw [h] at hw ⊢
  generalize coords v = u at *
  obtain ⟨a,b,c,d,e⟩ := u
  change Folded.total true 0 a b c d e ≤ 4 at hw
  change Folded.total true 0 a b c d e = 0
  by_contra hh
  have := Folded.short_weights _ _ _ _ _ _ hh (by omega)
  omega

theorem by_counts {m N : ℕ} (u : Fin m → Tone N ⊤) (a b : ℕ)
    (ha : (neutral u).card ≤ a ∧ ∀ v ∈ neutral u, weight v = 10)
    (hb : (atCharge u 2).card ≤ b ∧ ∀ v ∈ atCharge u 2, Good v) :
    totalCost u ≤ a*14400+b*price m := by
  have hm : ∑ r ∈ neutral u, oddOp delta (-r) = 0 :=
    sum_eq_zero fun r hr => past_edge _ (by rw [weight_neg,ha.2 _ hr];decide)
  rw [totalCost,hm,zero_add]
  apply add_le_add
  · apply (neutral_bound u ha.2).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha.1) (by norm_num)
  · apply (triangle _).trans
    trans ∑ _v ∈ atCharge u 2, price m
    · apply sum_le_sum
      intro v hv
      exact signal_bound v (hb.2 v hv) (mem_atCharge.mp hv).2.2
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb.1) (by unfold price;positivity)

theorem cost : totalCost w ≤ 6*14400+7*price 17 := by
  simpa only [Nat.cast_ofNat] using by_counts w 6 7 neutral_data positive_data

theorem valid : Checks.Valid 34 := by
  apply balance_valid (by decide) (by decide) (by decide) four
  apply lt_of_le_of_lt (add_le_add le_rfl cost)
  norm_num [oddScale,oddMass,price]

theorem path34 : SmallLaw 34 := (Checks.uniform_of_valid valid).compress

theorem through_68 {N : ℕ} (hn : 2 ≤ N) (hc : NoCollision N) (ht : N ≤ 68) : SmallLaw N := by
  by_cases he : N%2 = 0
  · by_cases hh : N = 34
    · subst N
      exact path34
    exact odd_law hn hc he (by omega)
  by_cases h3 : 3 ∣ N+1
  · exact three_law hn hc h3
  exact outside_suffices hn hc (by unfold Interaction;omega)

end A60.ThirtyFive
end
