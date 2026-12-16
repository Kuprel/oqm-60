import A60.Ordinary

/-! Opposite slices in symmetric and antisymmetric grids. -/

noncomputable section
namespace A60.Census
open Finset Grid Polynomial

variable {n p m k i j : ℕ} {z : ℂ} {a b : Row} {sym : Bool}

def turn (sym : Bool) (x : ℤ) := if sym then x else -x

@[simp] theorem turn_abs (sym : Bool) (x : ℤ) : (turn sym x).natAbs = x.natAbs := by
  cases sym <;> simp [turn]

@[simp] theorem turn_twice (sym : Bool) (x : ℤ) : turn sym (turn sym x) = x := by
  cases sym <;> simp [turn]

def Reflect (n : ℕ) (sym : Bool) (a : Row) :=
  a 0 = 0 ∧ ∀ i, 0 < i → i < n → a (n-i) = turn sym (a i)

def folded (n : ℕ) (z : ℂ) (sym : Bool) : Space Row (Fin n → ℤ) :=
  ⟨fun a => Reflect n sym a ∧ vanishes n z a,fun a => weight n a / 2,Small n,readRow n⟩

theorem paired_sum {M : Type} [AddCommMonoid M] (hn : Odd n) (f : ℕ → M)
    (he : ∀ i, 0 < i → i < n → f (n-i) = f i) :
    (∑ j ∈ range n, f j) = f 0 + 2 • ∑ i ∈ range (n/2), f (i+1) := by
  obtain ⟨t,rfl⟩ := hn
  rw [Words.sum_odd_range,show (2*t+1)/2=t by omega,
    ← Fin.sum_univ_eq_sum_range (fun i => f (i+1)) t,two_smul,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show 2*t-i.val = 2*t+1-(i.val+1) by omega,he _ (by omega) (by omega)]

theorem Reflect.even (h : Reflect n sym a) (hn : Odd n) : weight n a = 2*(weight n a/2) := by
  have hh := paired_sum hn (fun i => (a i).natAbs)
    (fun i hi hi' => by rw [h.2 i hi hi',turn_abs])
  rw [weight,hh,h.1,Int.natAbs_zero,zero_add,smul_eq_mul]
  omega

theorem at_center (hp : 0 < p) (hj : j < m) :
    slices p m k a 0 j = a (p*j) := by
  simp only [slices,posAt,mul_zero,zero_add,Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left hj hp)]

theorem Reflect.center (h : Reflect (p*m) sym a) (hp : 0 < p) (hm : 0 < m) (k : ℕ) :
    Reflect m sym (slices p m k a 0) := by
  constructor
  · rw [at_center hp hm,mul_zero,h.1]
  intro i hi hi'
  rw [at_center hp (by omega),at_center hp hi',Nat.mul_sub,
    h.2 _ (Nat.mul_pos hp hi) (Nat.mul_lt_mul_of_pos_left hi' hp)]

def reverseAt (m k j : ℕ) := if k = m then (if j = 0 then 0 else m-j) else m-1-j

theorem reverse_prop (hj : j < m) (hk : k = m ∨ k = 1) :
    reverseAt m k j < m ∧ reverseAt m k (reverseAt m k j) = j ∧
    m ∣ k + j + reverseAt m k j := by
  unfold reverseAt
  split_ifs <;> first | omega | exact ⟨by omega,by omega,2,by omega⟩ |
    exact ⟨by omega,by omega,1,by omega⟩

theorem Reflect.opposite (h : Reflect (p*m) sym a) (hp : 0 < p) (hm : 0 < m)
    (hc : p.Coprime k) (hk : k = m ∨ k = 1) (hi : 0 < i) (hi' : i < p)
    (hj : j < m) :
    slices p m k a (p-i) (reverseAt m k j) = turn sym (slices p m k a i j) := by
  let x := posAt p m k i j
  let y := posAt p m k (p-i) (reverseAt m k j)
  have hq := Nat.mul_pos hp hm
  have hx : x < p*m := Nat.mod_lt _ hq
  have hy : y < p*m := Nat.mod_lt _ hq
  have hn : x ≠ 0 := by
    intro he
    have hh := index_inj (m:=m) hp hc (x₁:=(i,j)) (x₂:=(0,0))
      (by simp [hi',hj]) (by simp [hp,hm]) (by simpa [x,posAt] using he)
    exact hi.ne' (congrArg Prod.fst hh)
  have he : p*m ∣ x+y := by
    apply Nat.modEq_zero_iff_dvd.mp
    refine ((Nat.mod_modEq _ _).add (Nat.mod_modEq _ _)).trans ?_
    apply Nat.modEq_zero_iff_dvd.mpr
    rw [show k*i+p*j+(k*(p-i)+p*reverseAt m k j) =
      p*(k+j+reverseAt m k j) by
        calc
          _ = k*(i+(p-i))+p*j+p*reverseAt m k j := by ring
          _ = _ := by rw [Nat.add_sub_of_le hi'.le];ring]
    exact Nat.mul_dvd_mul_left _ (reverse_prop hj hk).2.2
  have hxy : y = p*m-x := by
    have hl := Nat.le_of_dvd (by omega : 0 < x+y) he
    have hmod : p*m ∣ x+y-p*m := Nat.dvd_sub he dvd_rfl
    by_contra hne
    have := Nat.le_of_dvd (by omega : 0 < x+y-p*m) hmod
    omega
  change a y = turn sym (a x)
  rw [hxy,h.2 x (by omega) hx]

end A60.Census
end

noncomputable section
namespace A60.Census
open Finset Grid Polynomial

variable {n p m k i j : ℕ} {z : ℂ} {a b : Row} {sym : Bool}

structure Cut (p m k : ℕ) : Prop where
  prime : p.Prime
  odd : Odd p
  pos : 0 < m
  inner : Odd m
  cop : p.Coprime k
  stride : k = m ∨ k = 1

namespace Cut
variable (d : Cut p m k)
include d

theorem outer_weight (h : Reflect (p*m) sym a) (hi : 0 < i) (hi' : i < p) :
    weight m (slices p m k a (p-i)) = weight m (slices p m k a i) := by
  have ht (j) (hj : j ∈ range m) := reverse_prop (mem_range.mp hj) d.stride
  symm
  apply sum_nbij' (reverseAt m k) (reverseAt m k)
    (fun j hj => mem_range.mpr (ht _ hj).1) (fun j hj => mem_range.mpr (ht _ hj).1)
    (fun j hj => (ht _ hj).2.1) (fun j hj => (ht _ hj).2.1)
  intro j hj
  rw [h.opposite d.prime.pos d.pos d.cop d.stride hi hi' (mem_range.mp hj),turn_abs]

theorem weight_split (h : Reflect (p*m) sym a) :
    weight (p*m) a = weight m (slices p m k a 0) +
      2 * ∑ i ∈ range (p/2), weight m (slices p m k a (i+1)) := by
  rw [weight_slices d.prime.pos d.pos d.cop,
    paired_sum d.odd (fun i => weight m (slices p m k a i))
      (fun _ hi hi' => d.outer_weight h hi hi'),smul_eq_mul]

theorem small (h : Reflect (p*m) sym a) (h₀ : Small m (slices p m k a 0))
    (ho : ∀ i, i < p/2 → Small m (slices p m k a (i+1))) : Small (p*m) a := by
  apply small_slices d.prime.pos d.pos d.cop
  intro i hi
  by_cases hh : i = 0
  · subst i;exact h₀
  by_cases ht : i ≤ p/2
  · simpa only [Nat.sub_add_cancel (show 1 ≤ i by omega)] using ho (i-1) (by omega)
  intro j hj
  have hr := reverse_prop hj d.stride
  have he := h.opposite d.prime.pos d.pos d.cop d.stride (i:=p-i) (by omega)
    (by omega) hr.1
  rw [Nat.sub_sub_self hi.le,hr.2.1] at he
  rw [he,turn_abs]
  have hx := ho (p-i-1) (by omega) _ hr.1
  rwa [Nat.sub_add_cancel (show 1 ≤ p-i by omega)] at hx

theorem recover (h : Reflect (p*m) sym a) (g : Reflect (p*m) sym b)
    (h₀ : readRow m (slices p m k a 0) = readRow m (slices p m k b 0))
    (ho : ∀ i, i < p/2 → readRow m (slices p m k a (i+1)) = readRow m (slices p m k b (i+1))) :
    readRow (p*m) a = readRow (p*m) b := by
  apply read_slices d.prime.pos d.pos d.cop
  intro i hi
  by_cases hh : i = 0
  · subst i;exact h₀
  by_cases ht : i ≤ p/2
  · simpa only [Nat.sub_add_cancel (show 1 ≤ i by omega)] using ho (i-1) (by omega)
  apply read_eq.mpr
  intro j hj
  have hr := reverse_prop hj d.stride
  have he := h.opposite d.prime.pos d.pos d.cop d.stride (i:=p-i) (by omega)
    (by omega) hr.1
  have he' := g.opposite d.prime.pos d.pos d.cop d.stride (i:=p-i) (by omega)
    (by omega) hr.1
  rw [Nat.sub_sub_self hi.le,hr.2.1] at he he'
  rw [he,he']
  have hx := read_eq.mp (ho (p-i-1) (by omega)) _ hr.1
  rw [Nat.sub_add_cancel (show 1 ≤ p-i by omega)] at hx
  rw [hx]

end Cut

end A60.Census
end

noncomputable section
namespace A60.Census
open Finset Grid Polynomial

variable {n p m k i j : ℕ} {z : ℂ} {a b : Row} {sym : Bool}

def permit (slots : ℚ) (sym : Bool) (r : ℚ) : Size :=
  ⟨slots,if sym then 1 else 0,if sym then r else 0,2*slots⟩

def pulse (p n : ℕ) : ℚ := if p ∣ n then 1 else 0
def rank (n : ℕ) := pulse 11 n + pulse 13 n + pulse 17 n
def allowance (n : ℕ) (sym : Bool) := permit ((n/2:ℕ):ℚ) sym (rank n)

theorem rank_bounds (n : ℕ) : 0 ≤ rank n ∧ rank n ≤ 3 := by
  unfold rank pulse
  split_ifs <;> norm_num

theorem pulse_mono (p : ℕ) (hd : m ∣ n) : pulse p m ≤ pulse p n := by
  unfold pulse
  split_ifs with h h'
  · exact le_rfl
  · exact (h' (dvd_trans h hd)).elim
  · norm_num
  · exact le_rfl

theorem rank_mono (hd : m ∣ n) : rank m ≤ rank n :=
  add_le_add (add_le_add (pulse_mono 11 hd) (pulse_mono 13 hd)) (pulse_mono 17 hd)

theorem rank_raise (hc : p.Coprime m) (hp : p = 11 ∨ p = 13 ∨ p = 17) :
    rank m + 1 ≤ rank (p*m) := by
  have hd : m ∣ p*m := dvd_mul_left _ _
  have h (l) (hl : l = p) : pulse l (p*m) = pulse l m + 1 := by
    have hn : ¬p ∣ m := fun h => by
      have := hc.eq_one_of_dvd h
      omega
    rw [hl,pulse,pulse,if_neg hn,if_pos (dvd_mul_right p m),zero_add]
  unfold rank
  have a := pulse_mono 11 hd
  have b := pulse_mono 13 hd
  have c := pulse_mono 17 hd
  rcases hp with h'|h'|h' <;> linarith [h _ h'.symm]

theorem permit_mono {s r t : ℚ} (sym : Bool) (h : r ≤ t) (k : ℕ) :
    (permit s sym r).limit k ≤ (permit s sym t).limit k := by
  simp only [Size.limit,permit]
  split_ifs <;> linarith

def Splits (p m k : ℕ) (z : ℂ) (a : Row) :=
  ∀ i, i < p → vanishes m (z^p) (slices p m k a i)

def budget (p m : ℕ) (sym : Bool) := permit ((p*m/2:ℕ):ℚ) sym (rank m)

theorem Cut.merge (d : Cut p m k) :
    (allowance m sym).add (plain ((↑(p/2:ℕ):ℚ)*m)) = budget p m sym := by
  have h : p*m/2 = m/2 + p/2*m := by
    have := d.odd
    have ht : p = 2*(p/2)+1 := by rcases this with ⟨a,ha⟩;omega
    conv_lhs => left;left;rw [ht]
    rw [add_mul,one_mul,mul_assoc]
    omega
  simp [allowance,Size.add,plain,permit,budget,h,mul_add]

theorem Cut.split_fits (d : Cut p m k)
    (h : Fits (folded m (z^p) sym) (allowance m sym))
    (g : Fits (ordinary m (z^p)) (plain m)) :
    Fits ((folded (p*m) z sym).keep (Splits p m k z)) (budget p m sym) := by
  rw [← d.merge]
  apply (h.product (g.batch (p/2))).pull (fun a =>
    (slices p m k a 0,fun i => slices p m k a (i+1)))
  · rintro a ⟨⟨ha,_⟩,_⟩
    change weight (p*m) a / 2 =
      weight m (slices p m k a 0)/2 + ∑ i ∈ range (p/2), weight m (slices p m k a (i+1))
    rw [d.weight_split ha]
    omega
  · rintro a ⟨⟨ha,_⟩,hs⟩ _
    exact ⟨⟨ha.center d.prime.pos d.pos k,hs 0 d.prime.pos⟩,fun i hi => hs (i+1) (by omega)⟩
  · rintro a ⟨⟨ha,_⟩,_⟩ _ ⟨h₀,ho⟩
    exact d.small ha h₀ ho
  · rintro a ⟨⟨ha,_⟩,_⟩ _ b ⟨⟨hb,_⟩,_⟩ _ he
    exact d.recover ha hb (congrArg Prod.fst he)
      fun i hi => congrFun (congrArg Prod.snd he) ⟨i,hi⟩

end A60.Census
end
