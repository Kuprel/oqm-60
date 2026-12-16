import A60.ThirtyThree

/-! Recovering symmetric short relations from half of one period. -/

noncomputable section
namespace A60.OddLines
open Words Triples Finset
variable {m t N p k : ℕ}

theorem rep_total {a : ℕ → ℤ} (hp : Grid.Periodic p k a) :
    Grid.total (p*k) a = p*Grid.total k a := by
  unfold Grid.total
  suffices hs : ∀ b : ℕ, b ≤ p → (∑ i ∈ range (b*k), a i) = b*∑ i ∈ range k, a i from hs p le_rfl
  intro b hb
  induction b with
  | zero => simp
  | succ b ih =>
    have hl : (b+1)*k ≤ p*k := Nat.mul_le_mul_right _ hb
    rw [Nat.succ_mul,sum_range_add,ih (by omega),Nat.cast_succ,add_mul,one_mul]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    exact hp (b*k+j) (by rw [Nat.succ_mul] at hl;omega) j
      (by rw [Nat.succ_mul] at hl;omega) (by simp [Nat.ModEq])

def Symm (q : ℕ) (a : ℕ → ℤ) := ∀ i, 0 < i → i < q → a (q-i) = a i
def key (t : ℕ) (a : ℕ → ℤ) : V (Fin t) := fun i => a (i.val+1)

theorem fold_period {a : ℕ → ℤ} (hk : k = 2*t+1) (hp : 0 < p)
    (hr : Grid.Periodic p k a) (hs : Symm (p*k) a) (i : Fin t) : a (2*t-i.val) = key t a i := by
  have hq : k ≤ p*k := Nat.le_mul_of_pos_left _ hp
  have hh := (show p*k ≡ k [MOD k] by simp [Nat.ModEq]).sub
    (show i.val+1 ≤ p*k by omega) (by omega) (Nat.ModEq.refl (i.val+1))
  rw [show 2*t-i.val = k-(i.val+1) by omega,
    ← hr _ (by omega) _ (by omega) hh,hs _ (by omega) (by omega)]
  rfl

theorem key_bounds {a : ℕ → ℤ} (hk : k = 2*t+1) (hp : 0 < p)
    (hr : Grid.Periodic p k a) (hs : Symm (p*k) a) :
    Grid.weight (p*k) a = p*((a 0).natAbs + 2*weight (key t a)) ∧
    Grid.total (p*k) a = p*(a 0 + 2*charge (key t a)) := by
  rw [Grid.rep_weight _ hr,rep_total hr]
  have h := fold_period hk hp hr hs
  have h₁ : Grid.weight k a = (a 0).natAbs + 2*weight (key t a) := by
    rw [hk,Grid.weight,sum_odd_range,weight]
    simp only [h,sum_add_distrib,key]
    rw [two_mul (∑ i : Fin t, (a (i.val+1)).natAbs)]
  have h₂ : Grid.total k a = a 0 + 2*charge (key t a) := by
    rw [hk,Grid.total,sum_odd_range,charge]
    simp only [h,sum_add_distrib,key]
    rw [two_mul (∑ i : Fin t, a (i.val+1))]
  rw [h₁,h₂]
  exact ⟨rfl,rfl⟩

theorem recover {a b : ℕ → ℤ} (hk : k = 2*t+1) (hp : 0 < p)
    (ha : Grid.Periodic p k a) (hb : Grid.Periodic p k b)
    (hs : Symm (p*k) a) (hs' : Symm (p*k) b)
    (h₀ : a 0 = b 0) (he : key t a = key t b) :
    Grid.SameRow (p*k) a b := by
  intro i hi
  have hk' : 0 < k := by omega
  have hq : k ≤ p*k := Nat.le_mul_of_pos_left _ hp
  have hr := Nat.mod_lt i hk'
  rw [ha _ hi _ (hr.trans_le hq) (Nat.mod_modEq _ _).symm,
    hb _ hi _ (hr.trans_le hq) (Nat.mod_modEq _ _).symm]
  generalize i%k = j at hr ⊢
  by_cases hz : j = 0
  · rwa [hz]
  by_cases hj : j ≤ t
  · have h := congrFun he ⟨j-1,by omega⟩
    simpa [key,show j-1+1=j by omega] using h
  let r : Fin t := ⟨2*t-j,by omega⟩
  have h : 2*t-r.val = j := by dsimp [r];omega
  exact (h ▸ fold_period hk hp ha hs r : a j = key t a r) |>.trans
    ((congrFun he r).trans (h ▸ fold_period hk hp hb hs' r : b j = key t b r).symm)

end A60.OddLines
end

noncomputable section
namespace A60.OddLines
open Words Triples Finset
variable {m t N p k : ℕ}

def residue (q : ℕ) (s : ℤ) (v : V (Fin m)) :=
  Grid.Minus (mirror v) (Grid.stripe q 11 0 s)

theorem count_multiples {g : ℕ} (hg : 0 < g) (l : ℕ) :
    (∑ i ∈ range (l*g), if g ∣ i then 1 else 0) = l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_eq_single_of_mem 0 (mem_range.mpr hg)]
    · simp
    · intro i hi hne
      have hh : ¬g ∣ l*g+i := fun h =>
        hne (Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_iff_right (dvd_mul_left _ _)).mpr h) (mem_range.mp hi))
      exact if_neg hh

theorem center_stats {q : ℕ} (hq : 0 < q) (hd : 11 ∣ q) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    Grid.weight q (Grid.stripe q 11 0 s) = 11 ∧ Grid.total q (Grid.stripe q 11 0 s) = 11*s := by
  have hg : 0 < q/11 := Nat.div_pos (Nat.le_of_dvd hq hd) (by decide)
  have hm := count_multiples hg 11
  rw [Nat.mul_div_cancel' hd] at hm
  have hw : Grid.weight q (Grid.stripe q 11 0 s) = 11 := by
    refine Eq.trans (sum_congr rfl ?_) hm
    intro i _
    simp only [Grid.stripe,Nat.modEq_zero_iff_dvd]
    split <;> rcases hs with rfl|rfl <;> simp
  refine ⟨hw,?_⟩
  rw [Grid.stripe_total (a:= Grid.stripe q 11 0 s) (d:=0) (l:=11) (fun _ _ => rfl) hs,hw]
  push_cast
  ring

theorem residue_symm {q : ℕ} (hq : q = 2*m+1) (hd : 11 ∣ q) (s : ℤ) (v : V (Fin m)) :
    Symm q (residue q s v) := by
  intro i hi hi'
  have hh := Nat.dvd_sub_iff_right hi'.le (Nat.div_dvd_of_dvd hd)
  have hu : mirror v (q-i) = mirror v i := by
    subst q
    exact mirror_symm v i hi hi'
  simp only [residue,Grid.Minus,Grid.stripe,Nat.modEq_zero_iff_dvd,hu,hh]

theorem residue_estimate {s : ℤ} {v : V (Fin m)}
    (hq : p*k = 2*m+1) (hk : k = 2*t+1) (hp : 0 < p)
    (h : Grid.Anomaly p k (mirror v) 11 0 s) (hc : charge v = 2)
    (hw : weight v ≤ 10) :
    let a := key t (residue (p*k) s v)
    p*(1+2*weight a) ≤ 31 ∧ (p:ℤ)*(-s+2*charge a) = 4-11*s := by
  have hd : 11 ∣ p*k := dvd_mul_of_dvd_right h.divides p
  obtain ⟨h₁,h₂⟩ := center_stats (by omega : 0 < p*k) hd h.sign
  let r := residue (p*k) s v
  obtain ⟨h₃,h₄⟩ := key_bounds hk hp (show Grid.Periodic p k r from h.periodic)
    (residue_symm hq hd s v)
  have hr : r 0 = -s := by simp [r,residue,Grid.Minus,Grid.stripe,mirror,Nat.ModEq]
  have h₀ : (r 0).natAbs = 1 := by rw [hr];rcases h.sign with rfl|rfl <;> decide
  rw [h₀] at h₃
  rw [hr] at h₄
  constructor
  · have hh : Grid.weight (p*k) r ≤
        Grid.weight (p*k) (mirror v) + Grid.weight (p*k) (Grid.stripe (p*k) 11 0 s) := by
      rw [Grid.weight,Grid.weight,Grid.weight,← sum_add_distrib]
      exact sum_le_sum fun i _ => Int.natAbs_sub_le _ _
    rw [← h₃]
    apply hh.trans
    rw [h₁,hq,mirror_weight]
    omega
  · rw [← h₄]
    unfold r residue Grid.Minus Grid.total
    rw [sum_sub_distrib]
    change Grid.total (p*k) (mirror v) - Grid.total (p*k) (Grid.stripe _ _ _ _) = _
    rw [h₂,hq,mirror_total,hc]
    norm_num

end A60.OddLines
end

noncomputable section
namespace A60.OddLines
open Words Triples Finset
variable {m t N p k : ℕ}

theorem nonpositive_residue {v : V (Fin m)} (hq : 7*k = 2*m+1)
    (hk : k = 2*t+1) (h : Grid.Anomaly 7 k (mirror v) 11 0 1)
    (hz : key t (residue (7*k) 1 v) = 0) (i : Fin m) : (v i).natAbs ≤ 1 := by
  let r := residue (7*k) 1 v
  have hr : r 0 = -1 := by simp [r,residue,Grid.Minus,Grid.stripe,mirror,Nat.ModEq]
  have hh : Grid.weight k r = 1 := by
    obtain ⟨h₁,_⟩ := key_bounds hk (by decide : 0 < 7) (a:=r) h.periodic
      (residue_symm hq (dvd_mul_of_dvd_right h.divides _) _ _)
    change key t r = 0 at hz
    rw [hr,hz,weight_zero,Grid.rep_weight r h.periodic] at h₁
    norm_num at h₁
    omega
  have hs (j) (hj : j < k) : r j = -1 ∨ r j = 0 := by
    by_cases he : j = 0
    · exact Or.inl (he ▸ hr)
    have hl : (r j).natAbs ≤ ∑ i ∈ (range k).erase 0, (r i).natAbs :=
      single_le_sum (f:=fun i => (r i).natAbs) (fun _ _ => Nat.zero_le _)
        (mem_erase.mpr ⟨he,mem_range.mpr hj⟩)
    rw [Grid.weight,← add_sum_erase _ _ (mem_range.mpr (show 0 < k by omega)),hr] at hh
    omega
  have hm := Nat.mod_lt (i.val+1) (show 0 < k by omega)
  have he : r (i.val+1) = r ((i.val+1)%k) := h.periodic _ (by omega) _ (by omega) (Nat.mod_modEq _ _).symm
  have hv : r (i.val+1) = -1 ∨ r (i.val+1) = 0 := by rw [he];exact hs _ hm
  simp only [r,residue,Grid.Minus,mirror_first,Grid.stripe] at hv
  split at hv <;> omega

def sign (p : ℕ) : ℤ := if p = 5 then -1 else 1

theorem special (hn : N+1 = p*k) (he : N%2 = 0) (hp : p = 5 ∨ p = 7)
    (hk : k = 2*t+1) (hf : Grid.Alone p k)
    {v : V (Fin (N/2))} (hv : v ∈ atCharge (Checks.oddList N) 2) :
    let a := key t (residue (p*k) (sign p) v)
    Grid.Anomaly p k (mirror v) 11 0 (sign p) ∧
      Good v ∧ (a = 0 ∨ ∃ i, a = unit i) := by
  have hq : p*k = 2*(N/2)+1 := by omega
  obtain ⟨hw,hz,hc⟩ := mem_atCharge.mp hv
  rcases odd_decompose he hn (Or.inr hp) hf v hw hz with hr|⟨l,s,hr⟩
  · have hh := rep_total hr
    rw [hq,mirror_total,hc] at hh
    rcases hp with rfl|rfl <;> norm_num at hh <;> omega
  rcases positive_anomaly hq (Or.inr hp) hw hc hr with ⟨h,_⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · omega
  · obtain ⟨hb,hh⟩ := residue_estimate hq hk (by decide) hr hc hw
    let a := key t (residue (5*k) (-1) v)
    have ha := wt_parity a
    norm_num at hb hh
    have hc' : charge a = 1 := by unfold a;omega
    have hw' : (weight a : ℤ) ≤ charge a := by unfold a at *;omega
    obtain ⟨i,hi⟩ := one_unit _ (positive_parts a hw') hc'
    refine ⟨hr,Or.inl ?_,Or.inr ⟨i,hi⟩⟩
    obtain ⟨x,h₁,h₂⟩ := hr.estimate
    rw [hq,mirror_total,hc] at h₁
    rw [hq,mirror_weight] at h₂
    norm_num at h₁ h₂
    omega
  · obtain ⟨hb,hh⟩ := residue_estimate hq hk (by decide) hr hc hw
    norm_num at hb hh
    have ha := wt_parity (key t (residue (7*k) 1 v))
    have h0 : key t (residue (7*k) 1 v) = 0 := weight_eq_zero.mp (by omega)
    refine ⟨hr,?_,Or.inl h0⟩
    obtain ⟨x,h₁,h₂⟩ := hr.estimate
    rw [hq,mirror_total,hc] at h₁
    rw [hq,mirror_weight] at h₂
    norm_num at h₁ h₂
    have := wt_parity v
    by_cases h : weight v = 10
    · exact Or.inl h
    · exact Or.inr ⟨by omega,nonpositive_residue hq hk hr h0⟩

end A60.OddLines
end

noncomputable section
namespace A60.OddLines
open Words Triples Finset
variable {m t N p k : ℕ}

theorem mirror_inj {v u : V (Fin m)} {q : ℕ} (hq : q = 2*m+1)
    (h : Grid.SameRow q (mirror v) (mirror u)) : v = u := by
  ext i
  rw [← mirror_first v,← mirror_first u]
  exact h _ (by omega)

theorem count_positive (hn : N+1 = p*k) (he : N%2 = 0) (hp : p = 5 ∨ p = 7)
    (hk : k = 2*t+1) (hf : Grid.Alone p k) :
    (atCharge (Checks.oddList N) 2).card ≤ t+1 := by
  have hq : p*k = 2*(N/2)+1 := by omega
  let F := fun v : V (Fin (N/2)) => key t (residue (p*k) (sign p) v)
  let R : Finset (V (Fin t)) := insert 0 (univ.image unit)
  have hR : R.card ≤ t+1 := by
    exact (card_insert_le _ _).trans (Nat.add_le_add (card_image_le.trans (by simp)) le_rfl)
  refine le_trans (card_le_card_of_injOn F ?_ ?_) hR
  · intro v hv
    rcases (special hn he hp hk hf hv).2.2 with h|⟨i,hi⟩
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨i,mem_univ _,hi.symm⟩))
  · intro v hv u hu hh
    have ha := (special hn he hp hk hf hv).1
    have hb := (special hn he hp hk hf hu).1
    have hd := dvd_mul_of_dvd_right ha.divides p
    have hr := recover hk (by omega : 0 < p) ha.periodic hb.periodic
      (residue_symm hq hd _ v) (residue_symm hq hd _ u)
      (by simp [Grid.Minus,mirror]) hh
    apply mirror_inj hq
    exact fun i hi => sub_left_inj.mp (hr i hi)

def neutral (w : Fin m → Tone N ⊤) := (atCharge w 0).erase 0

theorem neutral_case (hn : N+1 = p*k) (he : N%2 = 0) (hp : p = 5 ∨ p = 7)
    (hk : k = 2*t+1) (hf : Grid.Alone p k)
    {v : V (Fin (N/2))} (hv : v ∈ neutral (Checks.oddList N)) :
    Grid.Periodic p k (mirror v) ∧ weight v = 10 ∧
      ∃ i j : Fin t, key t (mirror v) = unit i - unit j := by
  obtain ⟨hv,hh⟩ := mem_erase.mp hv
  obtain ⟨hw,hz,hc⟩ := mem_atCharge.mp hh
  have hr := odd_periodic he hn (Or.inr hp) hf v hw hz
    (Or.inr ⟨by simp [Accept,hc],Or.inl hc⟩)
  have hq : p*k = 2*(N/2)+1 := by omega
  have hs : Symm (p*k) (mirror v) := by rw [hq]; exact mirror_symm v
  obtain ⟨ha,hb⟩ := key_bounds hk (by omega) hr hs
  rw [hq,mirror_weight,show mirror v 0 = 0 by simp [mirror],Int.natAbs_zero,zero_add] at ha
  rw [hq,mirror_total,show mirror v 0 = 0 by simp [mirror],hc] at hb
  have hne := mt weight_eq_zero.mp hv
  have hw' := wt_parity v
  have hu : weight v = 10 ∧ weight (key t (mirror v)) = 2 ∧ charge (key t (mirror v)) = 0 := by
    rcases hp with rfl|rfl <;> norm_num at ha hb <;> omega
  refine ⟨hr,hu.1,?_⟩
  rcases Triples.balanced _ (by rw [hu.2.1];decide) hu.2.2 with hh|⟨i,j,_,hh⟩
  · have := hu.2.1
    simp [hh] at this
  · exact ⟨i,j,hh⟩

theorem count_neutral (hn : N+1 = p*k) (he : N%2 = 0) (hp : p = 5 ∨ p = 7)
    (hk : k = 2*t+1) (hf : Grid.Alone p k) :
    (neutral (Checks.oddList N)).card ≤ t*t := by
  have hq : p*k = 2*(N/2)+1 := by omega
  let F := fun v : V (Fin (N/2)) => key t (mirror v)
  let R := (univ : Finset (Fin t × Fin t)).image fun u => unit u.1-unit u.2
  have hR : R.card ≤ t*t := card_image_le.trans (by simp)
  refine le_trans (card_le_card_of_injOn F ?_ ?_) hR
  · intro v hv
    obtain ⟨i,j,hh⟩ := (neutral_case hn he hp hk hf hv).2.2
    exact mem_image.mpr ⟨(i,j),mem_univ _,hh.symm⟩
  · intro v hv u hu hh
    have ha := (neutral_case hn he hp hk hf hv).1
    have hb := (neutral_case hn he hp hk hf hu).1
    exact mirror_inj hq (recover hk (by omega) ha hb (by rw [hq];exact mirror_symm v)
      (by rw [hq];exact mirror_symm u) (by simp [mirror]) hh)

end A60.OddLines
end

noncomputable section
namespace A60.OddLines
open Words Triples Finset
variable {m t N p k : ℕ}

variable {w : Fin m → Tone N ⊤}
def difference (v : V (Fin m)) (i j : Fin m) := oddOp delta (unit i-unit j-v)

def combined (R : Finset (V (Fin m))) (i j : Fin m) := ∑ v ∈ R, difference v i j

theorem mem_neutral {v : V (Fin m)} :
    v ∈ neutral w ↔ v ≠ 0 ∧ weight v ≤ 10 ∧ freq w v = 0 ∧ charge v = 0 := by
  rw [neutral,mem_erase,mem_atCharge]

theorem combined_symm (w : Fin m → Tone N ⊤) (i j : Fin m) :
    combined (neutral w) i j = combined (neutral w) j i := by
  have hh (v : V (Fin m)) : -v ∈ neutral w ↔ v ∈ neutral w := by simp [mem_neutral]
  unfold combined
  apply sum_bij' (fun v _ => -v) (fun v _ => -v)
    (fun v h => (hh v).mpr h) (fun v h => (hh v).mpr h)
    (fun _ _ => neg_neg _) (fun _ _ => neg_neg _)
  intro v _
  rw [difference,difference,show unit j-unit i- -v = -(unit i-unit j-v) by abel,
    odd_value,odd_value,charge_neg,shape_neg]
  simp

theorem diff_cost (v : V (Fin m)) (hw : weight v = 10) (i j : Fin m) (h : i ≠ j) :
    |difference v i j| ≤ hit v i * hit (-v) j * 576 := by
  have ha := wt_minus v i
  have hb := wt_plus (v-unit i) j
  rw [Pi.sub_apply,show unit i j = 0 from if_neg h.symm,sub_zero] at hb
  have he : weight (unit i-unit j-v) = weight (v-unit i+unit j) := by
    rw [← weight_neg,show -(unit i-unit j-v) = v-unit i+unit j by abel]
  unfold difference
  by_cases ht : 8 < weight (unit i-unit j-v)
  · rw [past_edge _ ht,abs_zero]
    exact mul_nonneg (mul_nonneg (hit_nonneg _ _) (hit_nonneg _ _)) (by norm_num)
  · have hi : 1 ≤ hit v i := by simpa using hit_ge v i 1 (by omega)
    have hj : 1 ≤ hit (-v) j := by simpa using hit_ge (-v) j 1 (by rw [Pi.neg_apply];omega)
    have hl := edge_limit (unit i-unit j-v) (by omega)
    nlinarith

theorem one_cost (v : V (Fin m)) (hw : weight v = 10) (hc : charge v = 0) :
    (off fun i j => |difference v i j|) ≤ 14400 := by
  have h : ∑ i, hit v i = 5 := by
    have h := hit_total v
    rw [hw,hc] at h
    norm_num at h
    linarith
  have h' : ∑ i, hit (-v) i = 5 := by
    have h := hit_total (-v)
    rw [weight_neg,charge_neg,hw,hc] at h
    norm_num at h
    linarith
  trans ∑ i, ∑ j, hit v i * hit (-v) j * 576
  · apply sum_le_sum
    intro i _
    refine (sum_le_sum fun j hj => diff_cost v hw i j (mem_erase.mp hj).1.symm).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ =>
      mul_nonneg (mul_nonneg (hit_nonneg _ _) (hit_nonneg _ _)) (by norm_num)
  · simp only [← sum_mul,← mul_sum,h,h']
    norm_num

theorem combine_cost (R : Finset (V (Fin m))) :
    (off fun i j => |combined R i j|) ≤ ∑ v ∈ R, off fun i j => |difference v i j| := by
  unfold off combined
  rw [sum_comm (s:=R)]
  apply sum_le_sum
  intro i _
  rw [sum_comm (s:=R)]
  exact sum_le_sum fun j _ => abs_sum_le_sum_abs _ _

theorem neutral_bound (w : Fin m → Tone N ⊤)
    (hw : ∀ v ∈ neutral w, weight v = 10) :
    (off fun i j => |combined (neutral w) i j|) ≤ (neutral w).card * (14400:ℚ) := by
  apply (combine_cost _).trans
  simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum (s:=neutral w) fun v hv =>
    one_cost v (hw v hv) (mem_neutral.mp hv).2.2.2)

end A60.OddLines
end

noncomputable section
namespace A60.OddLines
open Words Triples Finset
variable {m t N p k : ℕ}

open Multiplier

theorem read_zero_balance (w : Fin m → Tone N ⊤) {v : V (Fin m)} (hc : charge v = 0) :
    (∑ r ∈ atCharge w (charge v), oddOp delta (v-r)) =
      oddOp delta v + ∑ r ∈ neutral w, oddOp delta (v-r) := by
  rw [hc,← add_sum_erase _ _ (show 0 ∈ atCharge w 0 by simp),sub_zero]
  rfl

theorem mass_balance (w : Fin m → Tone N ⊤) :
    (oddSeed w).asRecipe.coeff 0 = oddMass m + ∑ r ∈ neutral w, oddOp delta (-r) := by
  have h := focus (w:=w) (Tone.zero N ⊤) 0 (by simp [Tone.zero]) (by simp) (by simp [Accept])
  rw [read_zero_balance w charge_zero] at h
  have h' : oddOp delta (0:V (Fin m)) = oddMass m := by
    rw [odd_value,charge_zero,if_pos rfl,Fintype.card_fin,shape_zero]
    exact odd_nil _
  simp only [Tone.zero,h',zero_sub] at h
  exact h

theorem balance_test (w : Fin m → Tone N ⊤) (hn : 0 < N) (x : Test m 0) :
    |(oddSeed w).asRecipe.coeff (request w x).packet -
      N * oddScale m * requested (Checks.goal N) 0 0 x| =
      lower (fun i j => |combined (neutral w) i j|) x +
      upper (fun i j => |response (atCharge w 2) i j|) x := by
  rw [focus _ _ (freq_test w x).symm (test_size x).1 (odd_test x).1]
  by_cases h : x.2.val < x.1.val
  · have hc : charge (testVec x) = 0 := by rw [testVec,dif_pos h];simp
    rw [← Fives.ideal hn x,read_zero_balance _ hc,add_sub_cancel_left]
    rw [lower,upper,testVec,dif_pos h,dif_pos h,dif_pos h,add_zero (M:=ℚ)]
    rfl
  · rw [(odd_test x).2.2]
    unfold upper lower testVec
    rw [dif_neg h,dif_neg h,dif_neg h,dif_pos (by omega)]
    simp [response,signal]

def totalCost (w : Fin m → Tone N ⊤) : ℚ :=
  (∑ r ∈ neutral w, oddOp delta (-r)) +
    (off fun i j => |combined (neutral w) i j|) + expense (response (atCharge w 2))

theorem balance_valid (he : N%2 = 0) (hn : 4 ≤ N) (hne : N ≠ 32)
    (h4 : FreeFour (Checks.oddList N) 0)
    (hc : oddMass ↑(N/2:ℕ) + totalCost (Checks.oddList N) < 2*↑(N/2:ℕ)*oddScale ↑(N/2:ℕ)) :
    Checks.Valid N := by
  let w := Checks.oddList N
  have hp := (odd_margin ↑(N/2:ℕ) (by exact_mod_cast (show 2 ≤ N/2 by omega))).1
  rw [Checks.Valid,dif_neg (by omega)]
  unfold Checks.Odd Checks.oddWeight
  rw [if_neg (by omega),dif_neg hne]
  refine ⟨_,h4.checks (by decide) _ _ _ (mul_pos (show 0 < (N:ℚ) by exact_mod_cast (show 0 < N by omega)) hp) ?_⟩
  simp only [balance_test (Checks.oddList N) (by omega : 0 < N),mul_add,sum_add_distrib]
  rw [mass_balance,
    lower_total (fun i j => |combined (neutral w) i j|) (fun i j => congrArg abs (combined_symm _ i j)),
    upper_total _ (response_symm _)]
  have hN : (N:ℚ) = 2*↑(N/2:ℕ) := by exact_mod_cast (show N = 2*(N/2) by omega)
  conv_rhs => rw [hN]
  unfold totalCost at hc
  simpa only [w,add_assoc] using hc

end A60.OddLines
end

noncomputable section
namespace A60.OddLines
open Words Triples Finset
variable {m t N p k : ℕ}

theorem margin (m : ℚ) (hm : 12 ≤ m) :
    oddMass m + ((m/5)*(m/5)*14400+(m/5+1)*price m) < 2*m*oddScale m := by
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hm
  unfold price oddMass oddScale
  apply sub_pos.mp
  ring_nf
  positivity

theorem odd_prime_family (hn : N+1 = p*k) (he : N%2 = 0) (hp : p = 5 ∨ p = 7)
    (hf : Grid.Alone p k) (hN : 24 ≤ N) : Checks.Valid N := by
  let t := k/2
  let w := Checks.oddList N
  have hk : k = 2*t+1 := by unfold t;rcases hp with rfl|rfl <;> omega
  have hq : p*k = 2*(N/2)+1 := by omega
  have hw (v) (hv : v ∈ neutral w) : weight v = 10 :=
    (neutral_case hn he hp hk hf hv).2.1
  apply balance_valid he (by omega) (by rcases hp with rfl|rfl <;> omega)
  · intro v hv _ hz
    have hr := odd_periodic he hn (Or.inr hp) hf v (by omega) hz (Or.inl hv)
    have hs : Symm (p*k) (mirror v) := by rw [hq]; exact mirror_symm v
    have hh := (key_bounds hk (by omega) hr hs).1
    rw [hq,mirror_weight,show mirror v 0 = 0 by simp [mirror],Int.natAbs_zero,zero_add] at hh
    exact weight_eq_zero.mp (by rcases hp with rfl|rfl <;> omega)
  apply lt_of_le_of_lt _ (margin _ (by exact_mod_cast (show 12 ≤ N/2 by omega)))
  apply add_le_add le_rfl
  have hz : ∑ r ∈ neutral w, oddOp delta (-r) = 0 :=
    sum_eq_zero fun r hr => past_edge _ (by rw [weight_neg,hw _ hr];decide)
  change totalCost w ≤ _
  rw [totalCost,hz,zero_add]
  have ht : (t:ℚ) ≤ ↑(N/2:ℕ)/5 := by
    apply (le_div_iff₀ (by norm_num : (0:ℚ) < 5)).mpr
    exact_mod_cast (show t*5 ≤ N/2 by rcases hp with rfl|rfl <;> omega)
  apply add_le_add
  · apply (neutral_bound w hw).trans
    have hc : ((neutral w).card:ℚ) ≤ (t:ℚ)*t := by exact_mod_cast count_neutral hn he hp hk hf
    exact mul_le_mul_of_nonneg_right (hc.trans (mul_self_le_mul_self (by positivity) ht)) (by norm_num)
  · apply (triangle _).trans
    trans ∑ _v ∈ atCharge w 2, price ↑(N/2:ℕ)
    · apply sum_le_sum
      exact fun v hv => signal_bound v (special hn he hp hk hf hv).2.1 (mem_atCharge.mp hv).2.2
    · rw [sum_const,nsmul_eq_mul]
      have hc : ((atCharge w 2).card:ℚ) ≤ t+1 := by exact_mod_cast count_positive hn he hp hk hf
      exact mul_le_mul_of_nonneg_right (hc.trans (add_le_add ht le_rfl)) (by unfold price;positivity)

theorem path54 : SmallLaw 54 := by
  apply UniformLaw.compress
  apply Checks.uniform_of_valid
  apply odd_prime_family (p:=5) (k:=11) rfl (by decide) (Or.inl rfl) _ (by decide)
  intro l hl hd
  have he := ((show Nat.Prime 11 by decide).dvd_iff_eq hl.ne_one).mp hd
  omega

end A60.OddLines
end

noncomputable section
namespace A60.OddLines
open Words Triples Finset
variable {m t N p k : ℕ}

theorem odd_valid (ha : Admissible (N+1)) (he : N%2 = 0) (h35 : ¬35 ∣ N+1) :
    Checks.Valid N := by
  by_cases h3 : 3 ∣ N+1
  · exact three_valid ha h3
  by_cases h : N < 24
  · exact outside_valid ha (by unfold Interaction;omega)
  by_cases h5 : 5 ∣ N+1
  · obtain ⟨k,hk⟩ := h5
    apply odd_prime_family hk he (Or.inl rfl) _ (by omega)
    intro l hl hd
    have hk' : l ∣ N+1 := dvd_trans hd ⟨5,by omega⟩
    by_cases hs : 11 ≤ l
    · exact Or.inr hs
    have hm : l = 2 ∨ l = 3 ∨ l = 5 ∨ l = 7 := by
      interval_cases l <;> first | decide | norm_num at hl
    rcases hm with rfl|rfl|rfl|rfl <;> omega
  by_cases h7 : 7 ∣ N+1
  · obtain ⟨k,hk⟩ := h7
    apply odd_prime_family hk he (Or.inr rfl) _ (by omega)
    intro l hl hd
    have hk' : l ∣ N+1 := dvd_trans hd ⟨7,by omega⟩
    by_cases hs : 11 ≤ l
    · exact Or.inr hs
    have hm : l = 2 ∨ l = 3 ∨ l = 5 ∨ l = 7 := by
      interval_cases l <;> first | decide | norm_num at hl
    rcases hm with rfl|rfl|rfl|rfl <;> omega
  exact outside_valid ha (by unfold Interaction;omega)

theorem odd_law (hn : 2 ≤ N) (hc : NoCollision N) (he : N%2 = 0) (h35 : ¬35 ∣ N+1) :
    SmallLaw N := (Checks.uniform_of_valid (odd_valid (hc.admissible hn) he h35)).compress

theorem through_33 (hn : 2 ≤ N) (hc : NoCollision N) (h : N ≤ 33) : SmallLaw N := by
  by_cases he : N%2 = 0
  · exact odd_law hn hc he (by omega)
  exact outside_suffices hn hc (by unfold Interaction;omega)

end A60.OddLines
end
