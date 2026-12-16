import A60.Seventy

/-! Cardinality bounds for the short relations of a disjoint union of grids. -/

noncomputable section
namespace A60.Census
open Finset

variable {α β γ δ : Type}

def Cap (P : α → Prop) (K : α → β) (c : ℚ) :=
  ∃ t : Finset β, (t.card : ℚ) ≤ c ∧ ∀ x, P x → K x ∈ t

namespace Cap
variable {P Q : α → Prop} {K : α → β} {b c : ℚ}

theorem mono (h : Cap P K b) (hp : ∀ x, Q x → P x) (hc : b ≤ c) : Cap Q K c := by
  obtain ⟨t,ht,hs⟩ := h
  exact ⟨t,ht.trans hc,fun x hx => hs x (hp x hx)⟩

theorem empty (hp : ∀ x, ¬P x) (hc : 0 ≤ c) : Cap P K c :=
  ⟨∅,by simpa using hc,fun x hx => (hp x hx).elim⟩

theorem union (h : Cap P K b) (g : Cap Q K c) : Cap (fun x => P x ∨ Q x) K (b+c) := by
  classical
  obtain ⟨s,hs,hp⟩ := h
  obtain ⟨t,ht,hq⟩ := g
  refine ⟨s ∪ t,?_,fun x hx => mem_union.mpr (hx.imp (hp x) (hq x))⟩
  exact le_trans (by exact_mod_cast card_union_le s t :
    ((s ∪ t).card:ℚ) ≤ s.card + (t.card : ℚ)) (add_le_add hs ht)

theorem from_codes [Inhabited β] (t : Finset γ) (ht : (t.card:ℚ) ≤ c)
    (f : α → γ) (hf : ∀ x, P x → f x ∈ t)
    (hi : ∀ x, P x → ∀ y, P y → f x = f y → K x = K y) : Cap P K c := by
  classical
  let g (i : γ) := if h : ∃ x, P x ∧ f x = i then K h.choose else default
  refine ⟨t.image g,(show ((t.image g).card:ℚ) ≤ t.card by exact_mod_cast card_image_le).trans ht,?_⟩
  intro x hx
  have h : ∃ y, P y ∧ f y = f x := ⟨x,hx,rfl⟩
  refine mem_image.mpr ⟨f x,hf x hx,?_⟩
  rw [show g (f x) = K h.choose from dif_pos h]
  exact hi _ h.choose_spec.1 _ hx h.choose_spec.2

theorem pull [Inhabited β] {F : γ → Prop} {L : γ → δ} (h : Cap F L c)
    (f : α → γ) (hf : ∀ x, P x → F (f x))
    (hi : ∀ x, P x → ∀ y, P y → L (f x) = L (f y) → K x = K y) : Cap P K c := by
  obtain ⟨t,ht,hs⟩ := h
  exact from_codes t ht (L ∘ f) (fun x hx => hs _ (hf x hx)) hi

theorem prod {F : γ → Prop} {L : γ → δ} (h : Cap P K b) (g : Cap F L c) :
    Cap (fun x : α × γ => P x.1 ∧ F x.2) (fun x => (K x.1,L x.2)) (b*c) := by
  obtain ⟨s,hs,hp⟩ := h
  obtain ⟨t,ht,hq⟩ := g
  refine ⟨s ×ˢ t,?_,fun x hx => mem_product.mpr ⟨hp _ hx.1,hq _ hx.2⟩⟩
  rw [card_product,Nat.cast_mul]
  exact mul_le_mul hs ht (by positivity) (le_trans (by positivity) hs)

theorem count (h : Cap P K c) (s : Finset α) (hs : ∀ x ∈ s, P x)
    (hi : Set.InjOn K s) : (s.card:ℚ) ≤ c := by
  obtain ⟨t,ht,hm⟩ := h
  exact (show (s.card:ℚ) ≤ t.card by
    exact_mod_cast card_le_card_of_injOn K (fun x hx => hm x (hs x hx)) hi).trans ht

end Cap

end A60.Census
end

noncomputable section
namespace A60.Census
open Finset

/-- n slots, s symmetric folded grids and t possible large exceptional primes. -/
structure Size where
  n : ℚ
  s : ℚ
  t : ℚ
  e : ℚ

def Size.add (a b : Size) : Size := ⟨a.n+b.n,a.s+b.s,a.t+b.t,a.e+b.e⟩

def Size.limit (a : Size) (k : ℕ) : ℚ :=
  if k = 5 then 2*a.n/5 + 2*a.s else
  if k = 7 then 2*a.n/7 + 2*a.t else
  if k = 8 then 18*a.s + 2*a.t else
  if k = 9 then 12*a.s + 2*a.t else
  if k = 10 then (2*a.n/5+2*a.s)^2/2 + a.e + 12*a.t else 0

theorem Size.join (a b : Size) (k : ℕ) :
    (a.add b).limit k = a.limit k + b.limit k +
      (if k = 10 then a.limit 5 * b.limit 5 else 0) := by
  by_cases h : k = 10
  · subst k
    norm_num [limit,add]
    ring
  simp only [limit,add,if_neg h]
  split_ifs <;> ring

structure Space (α β : Type) where
  ok : α → Prop
  wt : α → ℕ
  units : α → Prop
  key : α → β

variable {α β γ δ : Type}

def Space.level (A : Space α β) (k : ℕ) (x : α) := A.ok x ∧ A.wt x = k

structure Fits (A : Space α β) (a : Size) : Prop where
  zero : ∀ x, A.level 0 x → ∀ y, A.level 0 y → A.key x = A.key y
  gap : ∀ x, A.ok x → A.wt x ≤ 10 → A.wt x = 0 ∨ A.wt x = 5 ∨ 7 ≤ A.wt x
  units : ∀ x, A.ok x → A.wt x < 10 → A.units x
  count : ∀ k, 0 < k → k ≤ 10 → Cap (A.level k) A.key (a.limit k)

def Space.join (A : Space α β) (B : Space γ δ) : Space (α × γ) (β × δ) :=
  ⟨fun x => A.ok x.1 ∧ B.ok x.2,fun x => A.wt x.1 + B.wt x.2,
   fun x => A.units x.1 ∧ B.units x.2,fun x => (A.key x.1,B.key x.2)⟩

variable {A : Space α β} {B : Space γ δ} {a b : Size}

theorem Fits.product [Inhabited β] [Inhabited δ] (h : Fits A a) (g : Fits B b) :
    Fits (A.join B) (a.add b) := by
  constructor
  · rintro ⟨x,y⟩ ⟨⟨hx,hy⟩,he⟩ ⟨x',y'⟩ ⟨⟨hx',hy'⟩,he'⟩
    change A.wt x + B.wt y = 0 at he
    change A.wt x' + B.wt y' = 0 at he'
    exact Prod.ext (h.zero x ⟨hx,by omega⟩ x' ⟨hx',by omega⟩)
      (g.zero y ⟨hy,by omega⟩ y' ⟨hy',by omega⟩)
  · rintro ⟨x,y⟩ ⟨hx,hy⟩ he
    simp only [Space.join] at he ⊢
    have := h.gap x hx (by omega)
    have := g.gap y hy (by omega)
    omega
  · rintro ⟨x,y⟩ ⟨hx,hy⟩ he
    change A.wt x + B.wt y < 10 at he
    exact ⟨h.units x hx (by omega),g.units y hy (by omega)⟩
  · intro k hk hk'
    let L (x : α × γ) := A.level k x.1 ∧ B.level 0 x.2
    let R (x : α × γ) := A.level 0 x.1 ∧ B.level k x.2
    let M (x : α × γ) := k = 10 ∧ A.level 5 x.1 ∧ B.level 5 x.2
    have hl : Cap L (A.join B).key (a.limit k) :=
      (h.count k hk hk').pull Prod.fst (fun _ hx => hx.1)
        (fun x hx y hy he => Prod.ext he (g.zero _ hx.2 _ hy.2))
    have hr : Cap R (A.join B).key (b.limit k) :=
      (g.count k hk hk').pull Prod.snd (fun _ hx => hx.2)
        (fun x hx y hy he => Prod.ext (h.zero _ hx.1 _ hy.1) he)
    have hm : Cap M (A.join B).key (if k = 10 then a.limit 5 * b.limit 5 else 0) := by
      split
      · exact ((h.count 5 (by decide) (by decide)).prod (g.count 5 (by decide) (by decide))).mono
          (fun _ hx => hx.2) le_rfl
      · rename_i hne
        exact Cap.empty (fun _ hx => hne hx.1) le_rfl
    rw [Size.join]
    refine ((hl.union hr).union hm).mono ?_ le_rfl
    rintro ⟨x,y⟩ ⟨⟨hx,hy⟩,he⟩
    change A.wt x + B.wt y = k at he
    by_cases h₁ : A.wt x = 0
    · exact Or.inl (Or.inr ⟨⟨hx,h₁⟩,⟨hy,by dsimp;omega⟩⟩)
    by_cases h₂ : B.wt y = 0
    · exact Or.inl (Or.inl ⟨⟨hx,by dsimp;omega⟩,⟨hy,h₂⟩⟩)
    have := h.gap x hx (by omega)
    have := g.gap y hy (by omega)
    exact Or.inr ⟨by omega,⟨hx,by dsimp;omega⟩,⟨hy,by dsimp;omega⟩⟩

end A60.Census
end

noncomputable section
namespace A60.Census
open Finset

variable {α β γ δ : Type} {A : Space α β} {B : Space γ δ} {a b : Size}

theorem Fits.pull [Inhabited β] (h : Fits B b) (f : α → γ)
    (hw : ∀ x, A.ok x → A.wt x = B.wt (f x))
    (hf : ∀ x, A.ok x → A.wt x ≤ 10 → B.ok (f x))
    (hu : ∀ x, A.ok x → A.wt x < 10 → B.units (f x) → A.units x)
    (hi : ∀ x, A.ok x → A.wt x ≤ 10 → ∀ y, A.ok y → A.wt y ≤ 10 →
      B.key (f x) = B.key (f y) → A.key x = A.key y) : Fits A b := by
  have level (k) (hk : k ≤ 10) (x) (hx : A.level k x) : B.level k (f x) :=
    ⟨hf _ hx.1 (hx.2.trans_le hk),(hw _ hx.1).symm.trans hx.2⟩
  constructor
  · intro x hx y hy
    exact hi x hx.1 (hx.2.trans_le (by decide)) y hy.1 (hy.2.trans_le (by decide))
      (h.zero _ (level 0 (by decide) x hx) _ (level 0 (by decide) y hy))
  · intro x hx hle
    rw [hw x hx]
    exact h.gap _ (hf _ hx hle) ((hw _ hx).symm.trans_le hle)
  · intro x hx hlt
    exact hu _ hx hlt (h.units _ (hf _ hx hlt.le) ((hw _ hx).symm.trans_lt hlt))
  · intro k hk hk'
    exact (h.count k hk hk').pull f (level k hk') fun x hx y hy =>
      hi _ hx.1 (hx.2.trans_le hk') _ hy.1 (hy.2.trans_le hk')

def Space.batch (A : Space α β) (p : ℕ) : Space (ℕ → α) (Fin p → β) :=
  ⟨fun f => ∀ i, i < p → A.ok (f i),fun f => ∑ i ∈ range p, A.wt (f i),
   fun f => ∀ i, i < p → A.units (f i),fun f i => A.key (f i.val)⟩

def plain (n : ℚ) (c : ℚ := 2) : Size := ⟨n,0,0,c*n⟩

theorem Fits.batch [Inhabited β] {n c : ℚ} (h : Fits A (plain n c)) (p : ℕ) :
    Fits (A.batch p) (plain (p*n) c) := by
  induction p with
  | zero =>
    constructor
    · intro x _ y _
      funext i
      exact Fin.elim0 i
    · intro x _ _
      left
      simp [Space.batch]
    · intro _ _ _ i hi
      exact False.elim (Nat.not_lt_zero _ hi)
    · intro k hk _
      apply Cap.empty
      · rintro x ⟨_,he⟩
        simp [Space.batch] at he
        omega
      · simp [Size.limit,plain]
  | succ p ih =>
    rw [show plain ((↑(p+1 : ℕ):ℚ)*n) c = (plain (p*n) c).add (plain n c) by
      simp [plain,Size.add,add_mul,mul_add]]
    apply (ih.product h).pull (fun f => (f,f p))
    · intro f _
      exact sum_range_succ _ p
    · intro f hf _
      exact ⟨fun i hi => hf i (by omega),hf p (by omega)⟩
    · intro f _ _ hu i hi
      by_cases hh : i = p
      · subst i;exact hu.2
      exact hu.1 i (by omega)
    · intro f _ _ g _ _ he
      funext i
      by_cases hh : i.val = p
      · change A.key (f i.val) = A.key (g i.val)
        rw [hh]
        exact congrArg Prod.snd he
      exact congrFun (congrArg Prod.fst he) ⟨i.val,by omega⟩

end A60.Census
end

noncomputable section
namespace A60.Census
open Finset

open Grid Polynomial

abbrev Row := ℕ → ℤ
def readRow (n : ℕ) (a : Row) (i : Fin n) := a i.val
def Small (n : ℕ) (a : Row) := ∀ i, i < n → (a i).natAbs ≤ 1
def vanishes (n : ℕ) (z : ℂ) (a : Row) := aeval z (row n a) = 0
def ordinary (n : ℕ) (z : ℂ) : Space Row (Fin n → ℤ) :=
  ⟨vanishes n z,weight n,Small n,readRow n⟩

variable {n p m k : ℕ} {z : ℂ} {a b : Row}

theorem read_eq : readRow n a = readRow n b ↔ SameRow n a b :=
  ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h i i.isLt⟩

theorem zero_entry (h : weight n a = 0) (i) (hi : i < n) : a i = 0 := by
  have := (sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (a i).natAbs)).mp h i (mem_range.mpr hi)
  exact Int.natAbs_eq_zero.mp this

theorem zeros (ha : weight n a = 0) (hb : weight n b = 0) : readRow n a = readRow n b :=
  read_eq.mpr fun i hi => (zero_entry ha i hi).trans (zero_entry hb i hi).symm

theorem read_slices (hp : 0 < p) (hm : 0 < m) (hc : p.Coprime k)
    (h : ∀ i, i < p → readRow m (slices p m k a i) = readRow m (slices p m k b i)) :
    readRow (p*m) a = readRow (p*m) b := by
  apply read_eq.mpr
  intro x hx
  obtain ⟨i,j,hi,hj,rfl⟩ := index_cover hp hm hc hx
  exact read_eq.mp (h i hi) j hj

theorem small_slices (hp : 0 < p) (hm : 0 < m) (hc : p.Coprime k)
    (h : ∀ i, i < p → Small m (slices p m k a i)) : Small (p*m) a := by
  intro x hx
  obtain ⟨i,j,hi,hj,rfl⟩ := index_cover hp hm hc hx
  exact h i hi j hj

theorem cascade (hp : 0 < p) (hm : 0 < m) (hc : p.Coprime k)
    {c : ℚ} (h : Fits (ordinary m (z^p)) (plain m c))
    (hs : ∀ a, vanishes (p*m) z a → weight (p*m) a ≤ 10 →
      ∀ i, i < p → vanishes m (z^p) (slices p m k a i)) :
    Fits (ordinary (p*m) z) (plain (p*m : ℕ) c) := by
  rw [Nat.cast_mul]
  apply (h.batch p).pull (slices p m k)
  · exact fun a _ => weight_slices hp hm hc a
  · exact hs
  · exact fun a _ _ hu => small_slices hp hm hc hu
  · exact fun x _ _ y _ _ he => read_slices hp hm hc fun i hi => congrFun he ⟨i,hi⟩

def signs : Finset ℤ := {-1,1}

theorem signs_mem (x : ℤ) : x ∈ signs ↔ x = 1 ∨ x = -1 := by
  simp [signs,or_comm]

theorem prime_fits (hp : p = 5 ∨ p = 7) (hz : IsPrimitiveRoot z p) :
    Fits (ordinary p z) (plain p 0) := by
  have hf (a) (ha : (ordinary p z).ok a) : ∀ i, i < p → a i = a 0 := by
    have hh : aeval z (row p a) = aeval z (row p (fun _ => 0)) := by
      change aeval z (row p a) = 0 at ha
      simp [ha,row_value] at ha ⊢
    simpa using (prime_row_iff (by rcases hp with rfl|rfl <;> decide) hz _ _).mp hh
  have hw (a) (ha : (ordinary p z).ok a) : (ordinary p z).wt a = p * (a 0).natAbs := by
    change weight p a = _
    rw [weight,sum_congr rfl (g:=fun _ => (a 0).natAbs)
      (fun i hi => congrArg Int.natAbs (hf a ha _ (mem_range.mp hi)))]
    simp
  constructor
  · exact fun x hx y hy => zeros hx.2 hy.2
  · intro a ha hh
    rw [hw a ha]
    rcases hp with rfl|rfl <;> omega
  · intro a ha hh j hj
    rw [hw a ha] at hh
    rw [hf a ha j hj]
    rcases hp with rfl|rfl <;> omega
  · intro k hk hk'
    let t : Finset ℤ := if k = 10 then {-2,2} else signs
    by_cases he : k = p ∨ (p = 5 ∧ k = 10)
    · apply Cap.from_codes t _ (fun a => a 0)
      · rintro a ⟨ha,hh⟩
        rw [hw a ha] at hh
        simp only [t,signs]
        split <;> simp only [mem_insert,mem_singleton] <;> rcases hp with rfl|rfl <;> omega
      · rintro x ⟨hx,_⟩ y ⟨hy,_⟩ h
        exact read_eq.mpr fun i hi => (hf x hx i hi).trans (h.trans (hf y hy i hi).symm)
      · rcases he with rfl|⟨rfl,rfl⟩
        · rcases hp with rfl|rfl <;> norm_num [t,signs,Size.limit,plain]
        · norm_num [t,Size.limit,plain]
    · apply Cap.empty
      · rintro a ⟨ha,hh⟩
        rw [hw a ha] at hh
        rcases hp with rfl|rfl <;> omega
      · unfold Size.limit plain
        split_ifs <;> positivity

end A60.Census
end

noncomputable section
namespace A60.Census
open Finset

open Grid Polynomial
variable {α β γ : Type} {A : Space α β} {n : ℕ}

theorem Cap.witness [Inhabited β] [Inhabited γ] {P : α → Prop} {K : α → β}
    {c : ℚ} (t : Finset γ) (ht : (t.card:ℚ) ≤ c) (R : α → γ → Prop)
    (hf : ∀ x, P x → ∃ i ∈ t, R x i)
    (hi : ∀ i ∈ t, ∀ x, P x → R x i → ∀ y, P y → R y i → K x = K y) : Cap P K c := by
  classical
  let f (x) := if h : P x then (hf x h).choose else default
  have hh (x) (hx : P x) : f x ∈ t ∧ R x (f x) := by
    simp only [f,dif_pos hx]
    exact (hf x hx).choose_spec
  apply Cap.from_codes t ht f (fun x hx => (hh x hx).1)
  intro x hx y hy he
  exact hi _ (hh x hx).1 x hx (hh x hx).2 y hy (he.symm ▸ (hh y hy).2)

theorem plain_nonneg (n c : ℚ) (hn : 0 ≤ n) (hc : 0 ≤ c) (k : ℕ) :
    0 ≤ (plain n c).limit k := by
  simp only [Size.limit,plain]
  split_ifs <;> positivity

theorem plain_relax {n : ℚ} (hn : 0 ≤ n) (h : Fits A (plain n 0)) :
    Fits A (plain n) := by
  refine ⟨h.zero,h.gap,h.units,fun k hk hk' => (h.count k hk hk').mono (fun _ hx => hx) ?_⟩
  simp only [plain,Size.limit]
  split_ifs <;> linarith

def Space.keep (A : Space α β) (P : α → Prop) : Space α β :=
  { A with ok := fun x => A.ok x ∧ P x }

theorem blank {z : ℂ} (h : ∀ a, vanishes n z a → weight n a ≤ 10 → weight n a = 0) :
    Fits (ordinary n z) (plain n) := by
  constructor
  · exact fun _ hx _ hy => zeros hx.2 hy.2
  · exact fun a ha hw => Or.inl (h a ha hw)
  · intro a ha hw i hi
    rw [zero_entry (h a ha hw.le) i hi]
    decide
  · intro k hk hk'
    apply Cap.empty _ (plain_nonneg _ _ (by positivity) (by norm_num) _)
    rintro a ⟨ha,hw⟩
    exact hk.ne' (hw.symm.trans (h a ha (hw.trans_le hk')))

def Pass5 (a : Row) := ∀ i, i < 7 → ∀ j, j < 5 →
  slices 7 5 5 a i j = slices 7 5 5 a i 0

def Line7 (a : Row) := ∃ j < 5, ∃ s ∈ signs, ∀ i, i < 7 → ∀ k, k < 5 →
  slices 7 5 5 a i k = if k = j then s else 0

def Cross (a : Row) := ∃ j < 5, ∃ s ∈ signs, ∃ r < 7, ∀ i, i < 7 → ∀ k, k < 5 →
  slices 7 5 5 a i k = (if k = j then s else 0) - (if i = r then s else 0)

end A60.Census
end
