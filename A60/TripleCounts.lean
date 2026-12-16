import A60.Stripes

/-! Coordinates of the exceptional relations for multiples of three. -/

noncomputable section
namespace A60.Triples
open Words Finset
variable {m t g l N : ℕ}

def mask (m g : ℕ) : V (Fin m) := fun i => if g ∣ i.val+1 then 1 else 0

def base (e : Layout m t) (g : ℕ) := mask m g - unit (e none)

theorem mask_charge : charge (mask m g) = (m/g : ℕ) := by
  unfold charge mask
  rw [Fin.sum_univ_eq_sum_range (fun i => if g ∣ i+1 then (1:ℤ) else 0)]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,Nat.succ_div (b:=g)]
    push_cast
    split <;> simp

theorem base_charge (e : Layout m t)
    (hl : l = 11 ∨ l = 13) (hq : l*g = 2*m+1) :
    charge (base e g) = (↑(l/2 : ℕ) : ℤ)-1 := by
  have hh : m/g = l/2 := by
    apply Nat.div_eq_of_lt_le <;> rcases hl with rfl|rfl <;> norm_num <;> omega
  rw [base,charge_sub,mask_charge,hh,charge_unit]

theorem one_mark (hm : m = 3*t+1) (hg : ¬g ∣ 2*t+1) (ho : g.Coprime 2)
    (x : Fin t) :
    let f := fun r => mask m g (labels hm (some (x,r)))
    (f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0) ∨ (f 0 = 1 ∧ f 1 = 0 ∧ f 2 = 0) ∨
    (f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 0) ∨ (f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 1) := by
  have hxt := x.isLt
  have h0 : (labels hm (some (x,0))).val = x.val := rfl
  have h1 : (labels hm (some (x,1))).val = 2*t-1-x.val := rfl
  have h2 : (labels hm (some (x,2))).val = 2*t+1+x.val := rfl
  have h01 (a : g ∣ x.val+1) (b : g ∣ 2*t-1-x.val+1) : False := by
    apply hg
    exact (show (x.val+1)+(2*t-1-x.val+1) = 2*t+1 by omega) ▸ dvd_add a b
  have h02 (a : g ∣ x.val+1) (b : g ∣ 2*t+1+x.val+1) : False := by
    apply hg
    apply (Nat.dvd_add_iff_left a).mpr
    rwa [show 2*t+1+(x.val+1) = 2*t+1+x.val+1 by omega]
  have h12 (a : g ∣ 2*t-1-x.val+1) (b : g ∣ 2*t+1+x.val+1) : False := by
    apply hg
    apply ho.dvd_of_dvd_mul_left
    exact (show (2*t-1-x.val+1)+(2*t+1+x.val+1) = 2*(2*t+1) by omega) ▸ dvd_add a b
  dsimp only [mask]
  rw [h0,h1,h2]
  split_ifs <;> simp_all

theorem flip_mask (hq : g ∣ 2*m+1) (i : Fin m) :
    (g ∣ 2*m-i.val) ↔ (g ∣ i.val+1) := by
  rw [show 2*m-i.val = 2*m+1-(i.val+1) by omega,Nat.dvd_sub_iff_right (by omega) hq]

theorem decomposed (hm : m = 3*t+1) (v : V (Fin m))
    (hp : Grid.Anomaly 3 (2*t+1) (mirror v) l 0 1) :
    ∃ h, v = base (labels hm) (3*(2*t+1)/l) - fill (labels hm) h := by
  let e := labels hm
  let g := 3*(2*t+1)/l
  obtain ⟨_,_,_,hg⟩ := hp.step (by decide) (by decide) (by omega)
  have hg' : g ∣ 2*m+1 := by rw [show 2*m+1 = 3*(2*t+1) by omega];exact hg
  let a := Grid.Minus (mirror v) (Grid.stripe (3*(2*t+1)) l 0 1)
  have hh (i : Fin m) : a (i.val+1) = v i-mask m g i := by
    simp only [a,Grid.Minus,Grid.stripe,mirror_first,Nat.modEq_zero_iff_dvd,mask,g]
  have hh' (i : Fin m) : a (2*m-i.val) = v i-mask m g i := by
    simp only [a,Grid.Minus,Grid.stripe,mirror_last,Nat.modEq_zero_iff_dvd,mask,flip_mask (show 3*(2*t+1)/l ∣ 2*m+1 from hg'),g]
  refine ⟨fun x => -a (x.val+1),?_⟩
  ext i
  obtain ⟨u,rfl⟩ := e.surjective i
  change v (e u) = mask m g (e u) - unit (e none) (e u) - fill e _ (e u)
  cases u with
  | none =>
    rw [fill_free,sub_zero,show unit (e none) (e none) = 1 by simp [unit]]
    have he : (e none).val = 2*t := rfl
    have h := hh (e none)
    rw [he,show a (2*t+1) = a 0 from hp.periodic _ (by omega) _ (by omega) (by simp [Nat.ModEq]),
      show a 0 = -1 by simp [a,Grid.Minus,Grid.stripe,mirror,Nat.ModEq]] at h
    omega
  | some p =>
    obtain ⟨x,r⟩ := p
    rw [fill_at,show unit (e none) (e (some (x,r))) = 0 by simp [unit],sub_zero,sub_neg_eq_add]
    apply sub_eq_iff_eq_add'.mp
    fin_cases r
    · exact (hh (e (some (x,0)))).symm
    · rw [← hh']
      have h1 : (e (some (x,1))).val = 2*t-1-x.val := rfl
      change a (2*m-(e (some (x,1))).val) = _
      rw [h1,show 2*m-(2*t-1-x.val) = x.val+1+2*(2*t+1) by omega]
      exact hp.periodic _ (by omega) _ (by omega) (by simp [Nat.ModEq])
    · rw [← hh]
      have h2 : (e (some (x,2))).val = 2*t+1+x.val := rfl
      change a ((e (some (x,2))).val+1) = _
      rw [h2,show 2*t+1+x.val+1 = x.val+1+(2*t+1) by omega]
      exact hp.periodic _ (by omega) _ (by omega) (by simp [Nat.ModEq])

end A60.Triples
end

noncomputable section
namespace A60.Triples
open Words Finset
variable {m t g l N : ℕ}

def rowCost (e : Layout m t) (g : ℕ) (h : V (Fin t)) (x : Fin t) : ℤ :=
  (∑ r : Fin 3, (((base e g - fill e h) (e (some (x,r)))).natAbs : ℤ)) -
  (∑ r : Fin 3, mask m g (e (some (x,r)))) - 2*(h x).natAbs + h x

theorem row_estimate (hm : m = 3*t+1) (hg : ¬g ∣ 2*t+1) (ho : g.Coprime 2)
    (h : V (Fin t)) (x : Fin t) :
    0 ≤ rowCost (labels hm) g h x ∧
      (0 ≤ h x → rowCost (labels hm) g h x = 0 → h x ≤ 1) := by
  have hs (r : Fin 3) : unit (labels hm none) (labels hm (some (x,r))) = 0 := by simp [unit]
  simp only [rowCost,Fin.sum_univ_three,Pi.sub_apply,fill_at,base,hs,sub_zero]
  rcases one_mark hm hg ho x with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;>
    dsimp only at a b c <;> rw [a,b,c] <;> omega

theorem cost_total (hm : m = 3*t+1) (hg : ¬g ∣ 2*t+1) (h : V (Fin t)) :
    let e := labels hm
    (∑ x, rowCost e g h x) =
      (weight (base e g - fill e h) : ℤ) - 1 - charge (mask m g) - 2*weight h + charge h := by
  let e := labels hm
  have hz : mask m g (e none) = 0 := by
    unfold mask
    rw [show (e none).val = 2*t by rfl,if_neg hg]
  have hf : (base e g - fill e h) (e none) = -1 := by
    simp [base,hz,unit]
  dsimp only
  unfold rowCost weight charge
  simp only [Nat.cast_sum,sum_add_distrib,sum_sub_distrib,← mul_sum]
  rw [← e.sum_comp (fun i => (((base e g - fill e h) i).natAbs : ℤ)),
    ← e.sum_comp (mask m g),Fintype.sum_option,Fintype.sum_option,
    Fintype.sum_prod_type,Fintype.sum_prod_type,hz,hf]
  norm_num
  ring

end A60.Triples
end

noncomputable section
namespace A60.Triples
open Words Finset
variable {m t g l N : ℕ}

theorem positive_parts (h : V (Fin t)) (he : (weight h : ℤ) ≤ charge h) :
    ∀ i, 0 ≤ h i := by
  have hn (i : Fin t) (_ : i ∈ univ) : 0 ≤ ((h i).natAbs : ℤ) - h i := by omega
  have hs : ∑ i, (((h i).natAbs : ℤ) - h i) ≤ 0 := by
    rw [sum_sub_distrib,← Nat.cast_sum]
    exact sub_nonpos.mpr he
  intro i
  have := (single_le_sum hn (mem_univ i)).trans hs
  omega

theorem two_unit (h : V (Fin t)) (hn : ∀ i, 0 ≤ h i) (hc : charge h = 2) :
    ∃ i j, i ≤ j ∧ h = unit i + unit j := by
  obtain ⟨i,hi⟩ : ∃ i, 0 < h i := by
    by_contra! h'
    have hz : h = 0 := funext fun i => le_antisymm (h' i) (hn i)
    simp [hz] at hc
  have hh : ∀ j, 0 ≤ (h-unit i) j := by
    intro j
    by_cases h' : j = i
    · subst j
      simp [unit]
      omega
    · simpa [unit,h'] using hn j
  have he : charge (h-unit i) = 1 := by simp [hc]
  obtain ⟨j,hj⟩ := one_unit _ hh he
  have hm := sub_eq_iff_eq_add.mp hj
  rcases le_total i j with hij|hij
  · exact ⟨i,j,hij,hm.trans (add_comm _ _)⟩
  · exact ⟨j,i,hij,hm⟩

theorem triple_parameters (hm : m = 3*t+1) (v : V (Fin m))
    (hp : Grid.Anomaly 3 (2*t+1) (mirror v) l 0 1)
    (hl : (l = 11 ∧ charge v = -2) ∨ (l = 13 ∧ charge v = 2)) (hw : weight v ≤ 10) :
    let e := labels hm
    let g := 3*(2*t+1)/l
    (weight v = 8 ∨ weight v = 10) ∧ (weight v = 8 → ∀ i, (v i).natAbs ≤ 1) ∧
    ((l = 11 ∧ ∃ i j, i ≤ j ∧ v = base e g - fill e (unit i + unit j)) ∨
     (l = 13 ∧ ∃ i, v = base e g - fill e (unit i))) := by
  let e := labels hm
  let g := 3*(2*t+1)/l
  obtain ⟨_,_,hn,hg⟩ := hp.step (by decide) (by decide) (by omega)
  have ho : g.Coprime 2 :=
    (Nat.coprime_two_right.mpr (show Odd (3*(2*t+1)) from ⟨3*t+1,by omega⟩)).of_dvd_left hg
  have hq : l*g = 2*m+1 := by
    rw [show 2*m+1 = 3*(2*t+1) by omega]
    exact Nat.mul_div_cancel' (dvd_mul_of_dvd_right hp.divides 3)
  obtain ⟨h,hv⟩ := decomposed hm v hp
  have hc := base_charge e (by omega : l = 11 ∨ l = 13) hq
  have hm' : charge (mask m g) = (↑(l/2 : ℕ) : ℤ) := by
    rw [base,charge_sub,charge_unit] at hc
    omega
  have ht : charge v = charge (base e g) - 3*charge h := by rw [hv,charge_sub,fill_charge]
  have he : ∑ x, rowCost e g h x = (weight v : ℤ)-1-↑(l/2 : ℕ)-2*weight h+charge h := by
    rw [hv,← hm']
    exact cost_total hm hn h
  have hh (x) (_ : x ∈ univ) : 0 ≤ rowCost e g h x := (row_estimate hm hn ho h x).1
  have hsum := sum_nonneg hh
  have hvp := wt_parity v
  have hhp := wt_parity h
  have hle : (weight h : ℤ) ≤ charge h := by omega
  have hnn := positive_parts h hle
  have hge : charge h ≤ weight h := by
    unfold charge weight
    rw [Nat.cast_sum]
    exact sum_le_sum fun i _ => by omega
  refine ⟨by omega,?_,?_⟩
  · intro h8 i
    have hz : ∑ x, rowCost e g h x = 0 := by omega
    obtain ⟨u,rfl⟩ := e.surjective i
    rw [hv]
    change ((base e g - fill e h) (e u)).natAbs ≤ 1
    cases u with
    | none =>
      have h0 : mask m g (e none) = 0 := if_neg hn
      simp [base,h0,unit]
    | some p =>
      obtain ⟨x,r⟩ := p
      have hu := (row_estimate hm hn ho h x).2 (hnn x)
        ((sum_eq_zero_iff_of_nonneg hh).mp hz x (mem_univ _))
      have hx := hnn x
      simp only [base,Pi.sub_apply,fill_at,show unit (e none) (e (some (x,r))) = 0 by simp [unit],
        sub_zero,mask]
      split <;> omega
  · rcases hl with ⟨hl,hv'⟩|⟨hl,hv'⟩
    · obtain ⟨i,j,hij,rfl⟩ := two_unit h hnn (by omega)
      exact Or.inl ⟨hl,i,j,hij,hv⟩
    · obtain ⟨i,rfl⟩ := one_unit h hnn (show charge h = 1 by omega)
      exact Or.inr ⟨hl,i,hv⟩

end A60.Triples
end

noncomputable section
namespace A60.Triples
open Words Finset
variable {m t g l N : ℕ}

open Bands Multiplier
variable {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

def atCharge (w : Fin m → Tone N S) (c : ℤ) :=
  (insert 0 (short w)).filter fun v => charge v = c

@[simp] theorem mem_atCharge {c : ℤ} {v : V (Fin m)} :
    v ∈ atCharge w c ↔ weight v ≤ 10 ∧ freq w v = 0 ∧ charge v = c := by
  by_cases h : v = 0 <;> simp [atCharge,h,and_assoc]

theorem focus (a : Tone N S) (v : V (Fin m))
    (ha : a.freq = freq w v) (hv : weight v ≤ 2) (hc : Accept true (charge v)) :
    (oddSeed w).asRecipe.coeff a.packet = ∑ r ∈ atCharge w (charge v), oddOp delta (v-r) := by
  have hr : Covers w (insert 0 (short w)) true := fun u hu _ =>
    short_covers w _ hu (by simp [Accept])
  rw [hr.odd a v ha hv hc,atCharge,sum_filter]
  refine sum_congr rfl fun r _ => ?_
  by_cases h : charge r = charge v
  · rw [if_pos h]
  · rw [if_neg h,odd_value,charge_sub,if_neg (sub_ne_zero.mpr (Ne.symm h))]

theorem neg_center {k : ℕ} {v : V (Fin m)}
    (h : Grid.Anomaly 3 k (mirror v) l 0 (-1)) :
    Grid.Anomaly 3 k (mirror (-v)) l 0 1 := by
  have hz : mirror (-v) = fun i => -mirror v i := by
    funext i
    unfold mirror
    split_ifs <;> simp
  have hp : Grid.Minus (mirror (-v)) (Grid.stripe (3*k) l 0 1) =
      fun j => -Grid.Minus (mirror v) (Grid.stripe (3*k) l 0 (-1)) j := by
    funext j
    simp only [hz,Grid.Minus,Grid.stripe]
    split <;> ring
  refine ⟨h.prime,h.divides,h.large,Or.inl rfl,?_,?_⟩
  · rw [hp]
    exact fun i hi j hj hij => congrArg Neg.neg (h.periodic i hi j hj hij)
  · obtain ⟨x,he,hb⟩ := h.estimate
    refine ⟨-x,?_,?_⟩
    · rw [hz,Grid.total,sum_neg_distrib]
      unfold Grid.total at he
      rw [he]
      ring
    · simpa [hz,Grid.weight] using hb

def elevens (e : Layout m t) (g : ℕ) (i j : Fin t) :=
  fill e (unit i + unit j) - base e g

def thirteens (e : Layout m t) (g : ℕ) (i : Fin t) :=
  base e g - fill e (unit i)

def Good (v : V (Fin m)) : Prop :=
  weight v = 10 ∨ (weight v = 8 ∧ ∀ i, (v i).natAbs ≤ 1)

theorem candidates (hn : N = 6*t+2) (hm : N/2 = 3*t+1) (hf : Grid.Alone 3 (2*t+1))
    {v : V (Fin (N/2))} (hv : v ∈ atCharge (Checks.oddList N) 2) :
    Good v ∧ ((11 ∣ 2*t+1 ∧ ∃ i j, i ≤ j ∧ v = elevens (labels hm) (3*(2*t+1)/11) i j) ∨
      (13 ∣ 2*t+1 ∧ ∃ i, v = thirteens (labels hm) (3*(2*t+1)/13) i)) := by
  obtain ⟨hw,hz,hc⟩ := mem_atCharge.mp hv
  rcases odd_decompose (by omega) (by omega : N+1 = 3*(2*t+1)) (Or.inl rfl) hf v hw hz
    with hp|⟨l,s,hp⟩
  · obtain ⟨h,rfl⟩ := periodic_fill hm _ hp
    rw [fill_charge] at hc
    omega
  rcases positive_anomaly (by omega) (Or.inl rfl) hw hc hp with ⟨_,h⟩|⟨he,_⟩|⟨he,_⟩
  · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · obtain ⟨hwt,hu,h⟩ := triple_parameters hm (-v) (neg_center hp)
        (Or.inl ⟨rfl,by simp [hc]⟩) (by simpa using hw)
      obtain ⟨_,i,j,hij,he⟩ := h.resolve_right (by simp)
      refine ⟨?_,Or.inl ⟨hp.divides,i,j,hij,?_⟩⟩
      · simp only [weight_neg,Pi.neg_apply,Int.natAbs_neg] at hwt hu
        exact hwt.elim (fun h8 => Or.inr ⟨h8,hu h8⟩) Or.inl
      · rw [← neg_neg v,he,neg_sub]
        rfl
    · obtain ⟨hwt,hu,h⟩ := triple_parameters hm v hp (Or.inr ⟨rfl,hc⟩) hw
      obtain ⟨_,i,he⟩ := h.resolve_left (by simp)
      exact ⟨hwt.elim (fun h8 => Or.inr ⟨h8,hu h8⟩) Or.inl,Or.inr ⟨hp.divides,i,he⟩⟩
  · contradiction
  · contradiction

end A60.Triples
end

noncomputable section
namespace A60.Triples
open Words Finset
variable {m t g l N : ℕ}

open Multiplier
def tri (t : ℕ) := (univ : Finset (Fin t × Fin t)).filter fun a => a.1 ≤ a.2

theorem tri_count (t : ℕ) : (tri t).card * 2 = t*(t+1) := by
  rw [tri,card_filter,Fintype.sum_prod_type_right]
  have hh (j : Fin t) : (∑ i : Fin t, if i ≤ j then 1 else 0) = j.val+1 := by
    rw [← card_filter,show (univ.filter fun i => i ≤ j) = Iic j by ext; simp, Fin.card_Iic]
  simp only [hh,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => i),add_mul,sum_range_id_mul_two]
  cases t <;> simp
  ring

theorem count_candidates (hn : N = 6*t+2) (hm : N/2 = 3*t+1) (hf : Grid.Alone 3 (2*t+1)) :
    let R := atCharge (Checks.oddList N) 2
    (R.card * 2 ≤ t*(t+1) + 2*t) ∧ (¬11 ∣ 2*t+1 → R.card ≤ t) := by
  let A := (tri t).image fun x => elevens (labels hm) (3*(2*t+1)/11) x.1 x.2
  let B := univ.image (thirteens (labels hm) (3*(2*t+1)/13))
  have ha : A.card ≤ (tri t).card := card_image_le
  have hb : B.card ≤ t := card_image_le.trans (by simp)
  have ht := tri_count t
  constructor
  · have hh : atCharge (Checks.oddList N) 2 ⊆ A ∪ B := by
      intro v hv
      rcases (candidates hn hm hf hv).2 with ⟨_,i,j,hij,rfl⟩|⟨_,i,rfl⟩
      · exact mem_union_left _ (mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hij⟩,rfl⟩)
      · exact mem_union_right _ (mem_image_of_mem _ (mem_univ i))
    have h := (card_le_card hh).trans (card_union_le _ _)
    omega
  · intro hd
    refine le_trans (card_le_card ?_) hb
    intro v hv
    obtain ⟨_,i,rfl⟩ := (candidates hn hm hf hv).2.resolve_left (fun h => hd h.1)
    exact mem_image_of_mem _ (mem_univ _)

theorem zero_set (hn : N = 6*t+2) (hm : N/2 = 3*t+1) (hf : Grid.Alone 3 (2*t+1)) :
    atCharge (Checks.oddList N) 0 = relations (labels hm) := by
  ext v
  rw [mem_atCharge,relations,mem_insert,mem_image]
  simp only [pairs,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨hw,hz,hc⟩
    have hp := odd_periodic (by omega) (by omega : N+1 = 3*(2*t+1)) (Or.inl rfl)
      hf v hw hz (Or.inr ⟨by simp [Accept,hc],Or.inl hc⟩)
    obtain ⟨h,rfl⟩ := periodic_fill hm v hp
    rw [fill_weight] at hw
    rw [fill_charge] at hc
    rcases balanced h (by omega) (by omega) with rfl|⟨i,j,hij,rfl⟩
    · exact Or.inl (fill_zero _)
    · exact Or.inr ⟨(i,j),hij,(fill_sub _ _ _).symm⟩
  · rintro (rfl|⟨⟨i,j⟩,h,rfl⟩)
    · simp
    · change i ≠ j at h
      exact ⟨by rw [rel_weight _ h];decide,by simp [rel,labels_lines hn hm],rel_charge _ _ _⟩

theorem all_four (hn : N = 6*t+2) (hm : N/2 = 3*t+1) (hf : Grid.Alone 3 (2*t+1)) :
    FreeFour (Checks.oddList N) 0 :=
  free_four (e:=labels hm) fun v hw hz =>
    periodic_fill hm v (odd_periodic (by omega) (by omega : N+1 = 3*(2*t+1))
      (Or.inl rfl) hf _ (by omega) hz (Or.inl hw))

theorem triple_mass (hn : N = 6*t+2) (hm : N/2 = 3*t+1) (hf : Grid.Alone 3 (2*t+1)) :
    (oddSeed (Checks.oddList N)).asRecipe.coeff 0 = oddMass (N/2:ℕ) + massAdj t := by
  have h := focus (w:=Checks.oddList N) (Tone.zero N ⊤) 0 (by simp [Tone.zero]) (by simp)
    (by simp [Accept])
  rw [charge_zero,zero_set hn hm hf,sum_relations] at h
  simp only [Tone.zero,sub_zero,odd_value,charge_zero,if_true,shape_zero,
    Fintype.card_fin,zero_sub,charge_neg,rel_charge,neg_zero,shape_neg] at h
  rw [h,show oddValue ↑(N/2) 0 = oddMass ↑(N/2) from odd_nil _]
  congr 1
  trans off (fun _ _ : Fin t => -72*↑(N/2:ℕ)-1728)
  · apply off_congr
    intro i j hij
    rw [rel_shape _ hij,odd_111111]
  · rw [off_eq,hm]
    simp [massAdj]
    ring

end A60.Triples
end
