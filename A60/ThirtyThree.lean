import A60.TripleLaw

/-! The five additional squares at q = 33. -/

noncomputable section
namespace A60.Triples
open Words Words.Table Finset Bands Multiplier
variable {m t N : ℕ}

variable {S : AddSubgroup ℝ} {w : Fin m → Tone N S}

def bonuses (e : Layout m t) (w : Fin m → Tone N S) :=
  Multiplier.sum fun x => normSq (fun r => w (e (some (x,r))))

def within (e : Layout m t) (v : V (Fin m)) : ℚ :=
  ∑ x : Fin t, ∑ r : Fin 3, ∑ s : Fin 3,
    if v = unit (e (some (x,r))) - unit (e (some (x,s))) then 1 else 0

theorem read_bonuses (e : Layout m t) (hw : FreeFour w 0)
    (a : Tone N S) (v : V (Fin m)) (ha : a.freq = freq w v)
    (hv : weight v ≤ 2) (hc : charge v % 2 = 0) :
    (bonuses e w).asRecipe.coeff a.packet = within e v := by
  let j (x : Fin t) (r : Fin 3) := e (some (x,r))
  have hs (x : Fin t) (r s : Fin 3) := (reads_one w).shift
    ((w (j x r)).sub (w (j x s))) (unit (j x r) - unit (j x s))
    (by simp [Tone.sub])
  have hr := reads_sum fun x => reads_sum fun r => reads_sum (hs x r)
  have he (u : V (Fin m)) (hu : weight u ≤ 4) (h : charge u % 2 = 0) :
      kernel w u = if u = 0 then 1 else 0 := by
    have hf : freq w u = 0 ↔ u = 0 := ⟨hw _ hu (fun _ => h),by rintro rfl;simp⟩
    simp [kernel,hf]
  have hp (x : Fin t) (r s : Fin 3) :
      kernel w (v-(unit (j x r)-unit (j x s))) =
      if v = unit (j x r) - unit (j x s) then 1 else 0 := by
    have hb : weight (unit (j x r)-unit (j x s)) ≤ 2 := (weight_sub _ _).trans (by simp)
    rw [he _ ((weight_sub v _).trans (Nat.add_le_add hv hb)) (by simp [hc])]
    simp [sub_eq_zero]
  have h₀ := hr a v (Or.inl ha)
  simp only [Finset.sum_apply,average] at h₀
  have hh (x : Fin t) (r s : Fin 3) : v + (unit (j x r) - unit (j x s)) =
      v - (unit (j x s) - unit (j x r)) := by abel
  rw [show (bonuses e w).asRecipe.coeff a.packet = _ from h₀]
  unfold within
  apply sum_congr rfl
  intro x _
  simp only [hh,hp,← Finset.sum_div,sum_add_distrib]
  rw [sum_comm (f:=fun (r s : Fin 3) => if v = unit (j x s) - unit (j x r) then (1:ℚ) else 0)]
  unfold j
  ring

theorem within_zero (e : Layout m t) : within e 0 = 3*t := by
  have he (x : Fin t) (r s : Fin 3) :
      (0 : V (Fin m)) = unit (e (some (x,r))) - unit (e (some (x,s))) ↔ r = s := by
    rw [eq_comm,sub_eq_zero,unit_injective.eq_iff]
    simp
  simp [within,he]
  ring

theorem within_plus (e : Layout m t) (i j : Fin m) : within e (unit i + unit j) = 0 := by
  have he (a b : Fin m) : unit i + unit j ≠ unit a - unit b := by
    intro h
    have := congrArg charge h
    norm_num at this
  simp [within,he]

theorem within_diff (e : Layout m t) {i j : Fin m} (h : i ≠ j) :
    within e (unit i - unit j) = if tag e i = tag e j then 1 else 0 := by
  have he (a b : Fin m) : unit i - unit j = unit a - unit b ↔ i = a ∧ j = b :=
    ⟨pair_unique h,by rintro ⟨rfl,rfl⟩;rfl⟩
  simp only [within,he]
  obtain ⟨u,rfl⟩ := e.surjective i
  obtain ⟨v,rfl⟩ := e.surjective j
  rcases u with _|⟨x,r⟩ <;> rcases v with _|⟨y,s⟩
  · contradiction
  · simp
  · simp
  · simp only [EmbeddingLike.apply_eq_iff_eq,Option.some.injEq,Prod.mk.injEq,tag_at]
    by_cases hxy : x = y
    · subst y
      simp [ite_and]
    · apply Eq.trans _ (if_neg hxy).symm
      apply sum_eq_zero
      intro z _
      by_cases hx : x = z <;> simp [hx,show x = z → y ≠ z by grind]

end A60.Triples
end

noncomputable section
namespace A60.Triples
open Words Words.Table Finset Bands Multiplier
variable {m t N : ℕ}

def e33 : Layout 16 5 := labels (by decide)

theorem alone33 : Grid.Alone 3 11 := by
  intro l hl hd
  have h : l = 11 := ((show Nat.Prime 11 by decide).dvd_iff_eq hl.ne_one).mp hd |>.symm
  omega

theorem five_squares : Checks.oddWeight 32 =
    (oddSeed (Checks.oddList 32)).add ((bonuses e33 (Checks.oddList 32)).scale 17072) := by
  rw [Checks.oddWeight,if_neg (by decide),dif_pos rfl,bonuses]
  have hh (x : Fin 5) :
      Checks.triple33 32 rfl x = fun r => Checks.oddList 32 (e33 (some (x,r))) := by
    funext r
    fin_cases r <;> rfl
  simp only [hh]

theorem adjusted33 : Adjusted 32 5 e33 17072 := by
  have h := all_four (N:=32) (t:=5) rfl rfl alone33
  dsimp only [Adjusted]
  rw [five_squares]
  constructor
  · change _ + 17072 * (bonuses e33 (Checks.oddList 32)).asRecipe.coeff 0 = _
    have hh := read_bonuses e33 h (Tone.zero 32 ⊤) 0
      (by simp [Tone.zero]) (by simp) (by simp)
    rw [within_zero] at hh
    change (bonuses e33 (Checks.oddList 32)).asRecipe.coeff 0 = _ at hh
    rw [hh]
    norm_num
    rfl
  · intro p
    let w := Checks.oddList 32
    change (oddSeed w).asRecipe.coeff _ + 17072 * (bonuses e33 w).asRecipe.coeff _ = _
    have hi := (test_size p).2
    rw [read_bonuses e33 h _ (testVec p) (freq_test _ p).symm (test_size p).1 (by omega)]
    congr 1
    unfold lower testVec
    by_cases hp : p.2.val < p.1.val
    · rw [dif_pos hp,dif_pos hp,within_diff _ (Fin.ne_of_val_ne (by dsimp;omega))]
      unfold bump
      split <;> norm_num <;> assumption
    · rw [dif_neg hp,dif_neg hp,dif_pos (by omega),within_plus,mul_zero]

theorem slack33 : slack 5 17072 = 697376 := by
  norm_num [slack,oddScale,oddMass,massAdj,edge,across,same]

end A60.Triples
end

noncomputable section
namespace A60.Triples
open Words Words.Table Finset Bands Multiplier
variable {m t N : ℕ}

abbrev Pair5 := Fin 5 × Fin 5

def distinct33 : List Pair5 :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def group33 (i : Fin 16) : ℕ :=
  if i.val < 5 then i.val else if i.val < 10 then 9-i.val else if i.val = 10 then 5 else i.val-11

def code33 (u : Pair5) (i : Fin 16) : ℤ :=
  (if group33 i = u.1.val then 1 else 0) + (if group33 i = u.2.val then 1 else 0) -
    ((if 3 ∣ i.val+1 then 1 else 0) - (if i.val = 10 then 1 else 0))

def vec33 (u : Pair5) := elevens e33 3 u.1 u.2

theorem group33_tag (i : Fin 16) (x : Fin 5) : tag e33 i = some x ↔ group33 i = x.val := by
  obtain ⟨u,rfl⟩ := e33.surjective i
  rcases u with _ | ⟨j,r⟩
  · rw [tag_free]
    change none = some x ↔ (5:ℕ) = x.val
    simp
    omega
  · rw [tag_at,Option.some.injEq,Fin.ext_iff]
    suffices h : group33 (e33 (some (j,r))) = j.val by rw [h]
    change group33 (label (show 16 = 3*5+1 by rfl) (some (j,r))) = j.val
    fin_cases r <;> norm_num [group33,label] <;> split_ifs <;> omega

theorem vec33_eq (u : Pair5) : vec33 u = code33 u := by
  have hh : fill e33 (unit u.1+unit u.2) = line e33 u.1 + line e33 u.2 := by
    ext i
    obtain ⟨x,rfl⟩ := e33.surjective i
    rcases x with _|⟨x,r⟩ <;> simp [line]
  funext i
  have h : i = e33 none ↔ i.val = 10 := Fin.ext_iff
  simp only [vec33,elevens,hh,Pi.sub_apply,Pi.add_apply,line_apply,group33_tag,base,mask,unit,h,code33]

set_option maxHeartbeats 1200000 in
theorem code33_weight : ∀ u : Pair5, (List.ofFn (fun i => (code33 u i).natAbs)).sum =
    if u.1 = u.2 then 10 else 8 := by decide +kernel

theorem vec33_weight (u : Pair5) : weight (vec33 u) = if u.1 = u.2 then 10 else 8 := by
  rw [vec33_eq,weight,← List.sum_ofFn]
  exact code33_weight u

theorem vec33_charge (u : Pair5) : charge (vec33 u) = 2 := by
  rw [vec33,elevens,charge_sub,fill_charge,charge_add,charge_unit,charge_unit,
    base_charge e33 (l:=11) (by decide) (by decide)]
  norm_num

theorem vec33_freq (u : Pair5) : freq (Checks.oddList 32) (vec33 u) =
    -freq (Checks.oddList 32) (base e33 3) := by
  have hh : fill e33 (unit u.1+unit u.2) = line e33 u.1 + line e33 u.2 := by
    ext i
    obtain ⟨x,rfl⟩ := e33.surjective i
    rcases x with _|⟨x,r⟩ <;> simp [line]
  have hz (x) : freq (Checks.oddList 32) (line e33 x) = 0 :=
    labels_lines (N:=32) (t:=5) rfl rfl x
  rw [vec33,elevens,hh,freq_sub,freq_add,hz,hz,add_zero,zero_sub]

end A60.Triples
end

noncomputable section
namespace A60.Triples
open Words Words.Table Finset Bands Multiplier
variable {m t N : ℕ}

def first33 := distinct33.toFinset.image vec33
def second33 := univ.image (fun i : Fin 5 => vec33 (i,i))
def actual33 := atCharge (Checks.oddList 32) 2

theorem distinct_spec : ∀ u : Pair5, u ∈ distinct33 ↔ u.1 < u.2 := by decide +kernel

theorem unique_vec33 : Set.InjOn vec33 ↑distinct33.toFinset := by
  rintro ⟨a,b⟩ ha ⟨c,d⟩ hb h
  have hab : a < b := (distinct_spec _).mp (List.mem_toFinset.mp ha)
  have hcd : c < d := (distinct_spec _).mp (List.mem_toFinset.mp hb)
  have he : unit a+unit b = unit c+unit d :=
    fill_injective e33 (sub_left_inj.mp h)
  by_cases h₁ : a < c
  · have hh := congrFun he a
    simp [unit,hab.ne,h₁.ne,(h₁.trans hcd).ne] at hh
  by_cases h₂ : c < a
  · have hh := congrFun he c
    simp [unit,hcd.ne,h₂.ne,(h₂.trans hab).ne] at hh
  have h₃ : a = c := by omega
  subst c
  exact Prod.ext rfl (unit_injective (add_left_cancel he))

theorem first_weight {v} (h : v ∈ first33) : weight v = 8 := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  rw [vec33_weight,if_neg ((distinct_spec u).mp (List.mem_toFinset.mp hu)).ne]

theorem second_weight {v} (h : v ∈ second33) : weight v = 10 := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp h
  rw [vec33_weight,if_pos rfl]

theorem separated33 : Disjoint first33 second33 := by
  refine disjoint_left.mpr fun v hv h => ?_
  have := first_weight hv
  have := second_weight h
  omega

theorem from_equations (hn : N = 6*t+2) (hm : N/2 = 3*t+1) (hf : Grid.Alone 3 (2*t+1))
    (v : V (Fin (N/2))) (hv : weight v ≤ 10 ∧ freq (Checks.oddList N) v = 0 ∧ charge v = 2) :
    Good v ∧ ((11 ∣ 2*t+1 ∧ ∃ i j, i ≤ j ∧ v = elevens (labels hm) (3*(2*t+1)/11) i j) ∨
      (13 ∣ 2*t+1 ∧ ∃ i, v = thirteens (labels hm) (3*(2*t+1)/13) i)) :=
  candidates hn hm hf (mem_atCharge.mpr hv)

theorem actual_equations (v : V (Fin 16)) (hv : v ∈ actual33) :
    weight v ≤ 10 ∧ freq (Checks.oddList 32) v = 0 ∧ charge v = 2 :=
  (mem_atCharge (w:=Checks.oddList 32) (c:=2) (v:=v)).mp hv

theorem exact33 (hne : actual33.Nonempty) : actual33 = first33 ∪ second33 := by
  have hh (v) (hv : v ∈ actual33) : ∃ u : Pair5, u.1 ≤ u.2 ∧ v = vec33 u := by
    have h := (from_equations (t:=5) (N:=32) rfl rfl alone33 v (actual_equations v hv)).2
    obtain ⟨_,a,b,hab,hv⟩ := h.resolve_right (fun h => (by decide : ¬13 ∣ 2*5+1) h.1)
    exact ⟨(a,b),hab,hv⟩
  obtain ⟨v,hv⟩ := hne
  obtain ⟨u,_,rfl⟩ := hh v hv
  unfold actual33 at hv
  have hz := ((mem_atCharge (w:=Checks.oddList 32) (c:=2) (v:=vec33 u)).mp hv).2.1
  rw [vec33_freq] at hz
  have hmem (x) : vec33 x ∈ actual33 := by
    unfold actual33
    exact (mem_atCharge (w:=Checks.oddList 32) (c:=2) (v:=vec33 x)).mpr ⟨by rw [vec33_weight];split <;> decide,by rw [vec33_freq,hz],vec33_charge _⟩
  apply Finset.ext
  intro w
  constructor
  · intro hw
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := hh w hw
    change a ≤ b at hab
    rcases lt_or_eq_of_le hab with h|rfl
    · exact mem_union_left _ (mem_image_of_mem _ (List.mem_toFinset.mpr ((distinct_spec _).mpr h)))
    · exact mem_union_right _ (mem_image_of_mem (fun i => vec33 (i,i)) (mem_univ a))
  · intro hw
    rcases mem_union.mp hw with hw|hw
    · obtain ⟨u,_,rfl⟩ := mem_image.mp hw
      exact hmem _
    · obtain ⟨u,_,rfl⟩ := mem_image.mp hw
      exact hmem _

end A60.Triples
end

noncomputable section
namespace A60.Triples
open Words Words.Table Finset Bands Multiplier
variable {m t N : ℕ}

def intSignal (u : Pair5) (i j : Fin 16) : ℤ :=
  if i = j then diag8 (code33 u i) else pair8 16 (code33 u i) (code33 u j)

def intMoment (i j : Fin 16) := (distinct33.map fun u => intSignal u i j).sum

def intRow (i : Fin 16) := (List.ofFn fun j =>
  if i = j then 2 * |intMoment i j| else |intMoment i j|).sum

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem signed33 : (List.ofFn intRow).sum = 581760 := by decide +kernel

theorem first_signal (hne : actual33.Nonempty) (u : Pair5) (hu : u ∈ distinct33.toFinset)
    (i j : Fin 16) : signal (vec33 u) i j = (intSignal u i j : ℚ) := by
  have h := mem_image_of_mem vec33 hu
  have he : vec33 u ∈ actual33 := by rw [exact33 hne];exact mem_union_left _ h
  have hw := first_weight h
  have hh := (from_equations (t:=5) (N:=32) rfl rfl alone33 _ (actual_equations _ he)).1
  have hn := (hh.resolve_left (by omega)).2
  rw [signal8 _ hw (vec33_charge u) hn,vec33_eq,intSignal]

theorem first_moment (hne : actual33.Nonempty) (i j : Fin 16) :
    response first33 i j = (intMoment i j : ℚ) := by
  rw [response,first33,sum_image unique_vec33]
  trans ∑ u ∈ distinct33.toFinset, (intSignal u i j : ℚ)
  · exact sum_congr rfl fun u hu => first_signal hne u hu i j
  · rw [intMoment,← List.sum_toFinset _ (show distinct33.Nodup by decide +kernel),Int.cast_sum]

theorem first_expense (hne : actual33.Nonempty) : expense (response first33) = 581760 := by
  trans ((List.ofFn intRow).sum : ℚ)
  · rw [expense,List.sum_ofFn,Int.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [intRow,List.sum_ofFn,Int.cast_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [first_moment hne,doubleCount]
    split <;> push_cast <;> rfl
  · rw [signed33];norm_num

end A60.Triples
end

noncomputable section
namespace A60.Triples
open Words Words.Table Finset Bands Multiplier
variable {m t N : ℕ}

theorem expense_union (R S : Finset (V (Fin m))) (h : Disjoint R S) :
    expense (response (R ∪ S)) ≤ expense (response R) + expense (response S) := by
  unfold expense response
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [sum_union h]
  by_cases he : i = j
  · simp only [doubleCount,if_pos he,← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
  · simp only [doubleCount,if_neg he]
    exact abs_add_le _ _

theorem second_expense : expense (response second33) ≤ 86400 := by
  have hs : second33.card ≤ 5 := card_image_le.trans (by simp)
  have hsc : (second33.card : ℚ) ≤ 5 := by exact_mod_cast hs
  apply (triangle second33).trans
  trans ∑ _v ∈ second33, (17280:ℚ)
  · refine sum_le_sum fun v hv => ten_expense v (second_weight hv) ?_
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact vec33_charge _
  · rw [sum_const,nsmul_eq_mul]
    linarith

theorem expense33 : expense (response actual33) < slack 5 17072 := by
  rw [slack33]
  by_cases h : actual33.Nonempty
  · rw [exact33 h]
    refine (expense_union _ _ separated33).trans_lt ?_
    rw [first_expense h]
    linarith [second_expense]
  · rw [not_nonempty_iff_eq_empty.mp h]
    norm_num [expense,response,doubleCount]

theorem valid33 : Checks.Valid 32 :=
  sufficient (t:=5) (N:=32) rfl rfl alone33 (by decide) adjusted33 expense33

theorem path32 : SmallLaw 32 := (Checks.uniform_of_valid valid33).compress

theorem all_triples (hn : N = 6*t+2) (ht : 4 ≤ t)
    (hf : Grid.Alone 3 (2*t+1)) : Checks.Valid N := by
  by_cases h : t = 5
  · rw [show N = 32 by omega]
    exact valid33
  · exact triple_tail hn ht h hf

theorem three_valid (ha : Admissible (N+1)) (hd : 3 ∣ N+1) : Checks.Valid N := by
  by_cases h : N ≤ 18
  · exact Base.through_eighteen ha h
  obtain ⟨_,h6,h15,h21⟩ := ha
  have ht : N = 6*(N/6)+2 := by omega
  apply all_triples ht (by omega)
  intro l hl hh
  have h' : l ∣ N+1 := dvd_trans hh ⟨3,by omega⟩
  by_cases hm : 11 ≤ l
  · exact Or.inr hm
  have he : l = 2 ∨ l = 3 ∨ l = 5 ∨ l = 7 := by
    interval_cases l <;> first | decide | norm_num at hl
  rcases he with rfl|rfl|rfl|rfl <;> omega

theorem three_law (hn : 2 ≤ N) (hc : NoCollision N) (hd : 3 ∣ N+1) : SmallLaw N :=
  (Checks.uniform_of_valid (three_valid (hc.admissible hn) hd)).compress

end A60.Triples
end
