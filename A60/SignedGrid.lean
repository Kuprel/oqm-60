import A60.FoldedCount

/-! Rotating a twisted row to its origin. -/

noncomputable section
namespace A60.Census
open Finset Grid Polynomial

variable {n p m k i j : ℕ} {z : ℂ} {a b : Row} {sym : Bool}

def rotate (n k : ℕ) (a : Row) (i : ℕ) := a ((i+k)%n)

theorem rotate_sum {A : Type} [AddCommMonoid A] (hn : 0 < n) (k) (f : ℕ → A) :
    (∑ i ∈ range n, f ((i+k)%n)) = ∑ i ∈ range n, f i := by
  let g := fun i => (i+k)%n
  have hi : Set.InjOn g (↑(range n) : Set ℕ) := by
    intro i hi j hj he
    exact (Nat.ModEq.add_right_cancel (Nat.ModEq.refl k)
      (show i+k ≡ j+k [MOD n] from he)).eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  have he : (range n).image g = range n := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (Nat.mod_lt _ hn)
    · rw [card_image_of_injOn hi]
  exact (sum_image hi).symm.trans (by rw [he])

theorem rotate_weight (hn : 0 < n) (k) (a : Row) : weight n (rotate n k a) = weight n a :=
  rotate_sum hn k (fun i => (a i).natAbs)

theorem rotate_kernel (hn : 0 < n) (hz : IsPrimitiveRoot z n) (ha : vanishes n z a) (k) :
    vanishes n z (rotate n k a) := by
  apply mul_right_cancel₀ (pow_ne_zero k (hz.ne_zero hn.ne'))
  rw [zero_mul,row_value,sum_mul]
  rw [vanishes,row_value,← rotate_sum hn k] at ha
  refine Eq.trans ?_ ha
  apply sum_congr rfl
  intro i _
  rw [mul_assoc,← pow_add,mod_power hz (Nat.mod_modEq (i+k) n)]
  rfl

theorem rotate_inv (hn : 0 < n) (hk : k ≤ n) (hi : i < n) :
    (i+(n-k))%n < n ∧ ((i+(n-k))%n+k)%n = i := by
  refine ⟨Nat.mod_lt _ hn,?_⟩
  rw [Nat.mod_add_mod,add_assoc,Nat.sub_add_cancel hk,Nat.add_mod_right,Nat.mod_eq_of_lt hi]

theorem rotate_read (hn : 0 < n) (hk : k ≤ n)
    (h : readRow n (rotate n k a) = readRow n (rotate n k b)) :
    readRow n a = readRow n b := by
  apply read_eq.mpr
  intro i hi
  have hh := read_eq.mp h _ (rotate_inv hn hk hi).1
  simpa only [rotate,(rotate_inv hn hk hi).2] using hh

theorem rotate_small (hn : 0 < n) (hk : k ≤ n) (h : Small n (rotate n k a)) :
    Small n a := by
  intro i hi
  simpa only [rotate,(rotate_inv hn hk hi).2] using h _ (rotate_inv hn hk hi).1

end A60.Census
end

noncomputable section
namespace A60.Census
open Finset Grid Polynomial

variable {n p m k i j : ℕ} {z : ℂ} {a b : Row} {sym : Bool}

def Skew (n b : ℕ) (a : Row) :=
  (∀ i, i < n-b → a (n-b-1-i) = -a i) ∧ ∀ i, n-b ≤ i → i < n → a i = 0

def signedGrid (n b : ℕ) (z : ℂ) : Space Row (Fin n → ℤ) :=
  ⟨fun a => Skew n b a ∧ vanishes n z a,fun a => weight n a/2,Small n,readRow n⟩

def offset (n b : ℕ) := if b = 0 then n/2 else n-1

theorem twist_zero (hn : Odd n) (h : Skew n 0 a) :
    Reflect n false (rotate n (n/2) (twist a)) := by
  obtain ⟨t,rfl⟩ := hn
  rw [show (2*t+1)/2 = t by omega]
  have hm (j) (hj : j ≤ 2*t) : twist a (2*t-j) = -twist a j := by
    have hh := h.1 j (by omega)
    rw [show 2*t+1-0-1-j = 2*t-j by omega] at hh
    have he : (-1:ℤ)^(2*t-j) = (-1:ℤ)^j := by
      apply mul_right_cancel₀ (pow_ne_zero j (by decide : (-1:ℤ) ≠ 0))
      rw [← pow_add,Nat.sub_add_cancel hj,← pow_add,← two_mul,
        pow_mul,pow_mul]
      norm_num
    simp [twist,hh,he]
  constructor
  · rw [rotate,zero_add,Nat.mod_eq_of_lt (by omega)]
    have hh := hm t (by omega)
    rw [show 2*t-t=t by omega] at hh
    omega
  intro i hi hi'
  rw [turn,if_neg (by decide : false ≠ true),rotate,rotate]
  have hx : (2*t+1-i+t)%(2*t+1) = 2*t-((i+t)%(2*t+1)) := by
    by_cases hl : i ≤ t
    · rw [show 2*t+1-i+t = t-i + (2*t+1) by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [show i+t = i-t-1+(2*t+1) by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
  rw [hx,hm _ (by have := Nat.mod_lt (i+t) (by omega : 0 < 2*t+1);omega)]

theorem twist_one (hn : Odd n) (h : Skew n 1 a) :
    Reflect n true (rotate n (n-1) (twist a)) := by
  obtain ⟨t,rfl⟩ := hn
  rw [show 2*t+1-1=2*t by omega]
  constructor
  · rw [rotate,zero_add,Nat.mod_eq_of_lt (by omega),twist,h.2 _ (by omega) (by omega),mul_zero]
  intro i hi hi'
  have hv (j) (hj : 0 < j) (hj' : j < 2*t+1) :
      (j+2*t)%(2*t+1) = j-1 := by
    rw [show j+2*t=j-1+(2*t+1) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  rw [rotate,rotate,hv i hi hi',hv _ (by omega) (by omega),turn,if_pos rfl,twist,twist]
  have hh := h.1 (i-1) (by omega)
  rw [show 2*t+1-1-1-(i-1) = 2*t+1-i-1 by omega] at hh
  have he : (-1:ℤ)^(2*t+1-i-1) = -((-1:ℤ)^(i-1)) := by
    apply mul_right_cancel₀ (pow_ne_zero i (by decide : (-1:ℤ) ≠ 0))
    rw [← pow_add,show 2*t+1-i-1+i = 2*t by omega,neg_mul,← pow_add,
      show i-1+i=2*(i-1)+1 by omega,pow_succ,pow_mul,pow_mul]
    norm_num
  rw [he,hh,neg_mul_neg]

end A60.Census
end

noncomputable section
namespace A60.Census
open Finset Grid Polynomial

variable {n p m k i j b : ℕ} {z : ℂ} {a u : Row}

def signedSize (n b : ℕ) := permit (((n-b)/2:ℕ):ℚ) (b == 1) 3

theorem signed_odd (hn : 0 < n) (h₂ : ¬2 ∣ n) (h₃ : ¬3 ∣ n)
    (hz : IsPrimitiveRoot z (2*n)) (hb : b ≤ 1) :
    Fits (signedGrid n b z) (signedSize n b) := by
  have ho := Nat.odd_iff.mpr (by omega : n%2 = 1)
  have h := folded_odd hn h₂ h₃ (neg_primitive ho hz) (b == 1)
  have h' : Fits (folded n (-z) (b == 1)) (signedSize n b) := by
    have hs : (n-b)/2 = n/2 := by omega
    rw [signedSize,hs]
    exact ⟨h.zero,h.gap,h.units,fun k hk hk' => (h.count k hk hk').mono
      (fun _ hh => hh) (permit_mono _ (rank_bounds _).2 k)⟩
  have hle : offset n b ≤ n := by unfold offset;split <;> omega
  apply h'.pull (fun a => rotate n (offset n b) (twist a))
  · intro a _
    change weight n a / 2 = weight n (rotate n (offset n b) (twist a)) / 2
    rw [rotate_weight hn,twist_wt]
  · intro a ha _
    refine ⟨?_,rotate_kernel hn (neg_primitive ho hz) (twist_kernel a ha.2) _⟩
    rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
    · exact twist_zero ho ha.1
    · exact twist_one ho ha.1
  · exact fun a _ _ hu => twist_small n a (rotate_small hn hle hu)
  · exact fun x _ _ y _ _ he => twist_read (rotate_read hn hle he)

theorem parity_entry (_hm : 0 < m) (hi : i < 2) (hj : j < m) :
    slices 2 m 1 a i j = a (i+2*j) := by
  rw [slices,posAt,one_mul,Nat.mod_eq_of_lt (by omega)]

theorem left_skew (hm : 0 < m) (ha : Skew (2*m) 1 a) :
    Skew m 0 (slices 2 m 1 a 0) := by
  constructor
  · intro j hj
    rw [parity_entry hm (by decide) (by omega),parity_entry hm (by decide) (by omega),
      show 0+2*(m-0-1-j) = 2*m-1-1-(0+2*j) by omega,ha.1 _ (by omega)]
  · intro j hj hj';omega

theorem right_skew (hm : 0 < m) (ha : Skew (2*m) 1 a) :
    Skew m 1 (slices 2 m 1 a 1) := by
  constructor
  · intro j hj
    rw [parity_entry hm (by decide) (by omega),parity_entry hm (by decide) (by omega),
      show 1+2*(m-1-1-j) = 2*m-1-1-(1+2*j) by omega,ha.1 _ (by omega)]
  · intro j hj hj'
    rw [parity_entry hm (by decide) hj',ha.2 _ (by omega) (by omega)]

theorem skew_even (_hn : 0 < n) (_hb : b ≤ 1) (ha : Skew n b a) :
    weight n a = 2*(weight n a/2) := by
  have ht : weight n a = weight (n-b) a := by
    symm
    apply sum_subset (range_mono (Nat.sub_le _ _))
    intro i hi hi'
    rw [ha.2 i (le_of_not_gt (mt mem_range.mpr hi')) (mem_range.mp hi)]
    rfl
  rw [ht]
  let f (i : ℕ) := (a i).natAbs
  let t := (n-b)/2
  have he (i) (hi : i < n-b) : f (n-b-1-i) = f i := by simp [f,ha.1 i hi]
  change (∑ i ∈ range (n-b), f i) = 2*((∑ i ∈ range (n-b), f i)/2)
  by_cases hd : n-b = t+t
  · have hh : (∑ i ∈ range (n-b), f i) = 2 * ∑ i ∈ range t, f i := by
      rw [hd,sum_range_add,← sum_range_reflect (fun j => f (t+j)) t,two_mul]
      congr 1
      apply sum_congr rfl
      intro j hj
      have := mem_range.mp hj
      rw [show t+(t-1-j) = n-b-1-j by omega,he j (by omega)]
    omega
  have ho : n-b = t+(t+1) := by unfold t at *;omega
  have hz : f t = 0 := by
    have h := ha.1 t (by omega)
    rw [show n-b-1-t = t by omega] at h
    unfold f
    omega
  have hh : (∑ i ∈ range (n-b), f i) = 2 * ∑ i ∈ range t, f i := by
    rw [ho,sum_range_add,← sum_range_reflect (fun j => f (t+j)) (t+1),sum_range_succ,
      show t+(t+1-1-t) = t by omega,hz,add_zero,two_mul]
    congr 1
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [show t+(t+1-1-j) = n-b-1-j by omega,he j (by omega)]
  omega

end A60.Census
end

noncomputable section
namespace A60.Census
open Finset Grid Polynomial

variable {n p m k i j b : ℕ} {z : ℂ} {a u : Row}

theorem parity_weight (hm : 0 < m) (a : Row) :
    weight (2*m) a = weight m (slices 2 m 1 a 0) + weight m (slices 2 m 1 a 1) := by
  rw [weight_slices (by decide) hm (Nat.coprime_one_right 2),sum_range_succ,sum_range_one]

theorem parity_zero (hm : 0 < m) (ha : Skew (2*m) 0 a) (hj : j < m) :
    slices 2 m 1 a 1 j = -slices 2 m 1 a 0 (m-1-j) := by
  rw [parity_entry hm (by decide) hj,parity_entry hm (by decide) (by omega),
    show 0+2*(m-1-j) = 2*m-0-1-(1+2*j) by omega,ha.1 _ (by omega),neg_neg]

theorem signed_left (hm : 0 < m) (h3 : ¬3 ∣ m) (hz : IsPrimitiveRoot z (2*(2*m))) :
    Fits (signedGrid (2*m) 0 z) (signedSize (2*m) 0) := by
  have hr : IsPrimitiveRoot (z^2) (2*m) := hz.pow (by omega) rfl
  have ho := ordinary_double hm h3 hr
  rw [show signedSize (2*m) 0 = plain m by simp [signedSize,permit,plain]]
  apply ho.pull (fun a => slices 2 m 1 a 0)
  · intro a ha
    have he : weight m (slices 2 m 1 a 1) = weight m (slices 2 m 1 a 0) := by
      rw [weight,weight,← sum_range_reflect (fun i => (slices 2 m 1 a 0 i).natAbs) m]
      apply sum_congr rfl
      intro i hi
      rw [parity_zero hm ha.1 (mem_range.mp hi),Int.natAbs_neg]
    change weight (2*m) a / 2 = weight m (slices 2 m 1 a 0)
    rw [parity_weight hm,he]
    omega
  · exact fun a ha _ => two_slices hm hz a ha.2 0 (by decide)
  · intro a ha _ hu
    apply small_slices (by decide) hm (Nat.coprime_one_right 2)
    intro i hi
    interval_cases i
    · exact hu
    intro j hj
    rw [parity_zero hm ha.1 hj,Int.natAbs_neg]
    exact hu _ (by omega)
  · intro a ha _ u hu _ he
    apply read_slices (by decide) hm (Nat.coprime_one_right 2)
    intro i hi
    interval_cases i
    · exact he
    apply read_eq.mpr
    intro j hj
    rw [parity_zero hm ha.1 hj,parity_zero hm hu.1 hj,
      read_eq.mp (show readRow m (slices 2 m 1 a 0) = readRow m (slices 2 m 1 u 0)
        from he) _ (by omega)]

theorem signed_right (hm : 0 < m) (hz : IsPrimitiveRoot z (2*(2*m)))
    (h : ∀ b, b ≤ 1 → Fits (signedGrid m b (z^2)) (signedSize m b)) :
    Fits (signedGrid (2*m) 1 z) (signedSize (2*m) 1) := by
  have hs : (signedSize m 0).add (signedSize m 1) = signedSize (2*m) 1 := by
    have he : (2*m-1)/2 = m/2 + (m-1)/2 := by omega
    simp [signedSize,Size.add,permit,he,mul_add]
  rw [← hs]
  apply ((h 0 (by decide)).product (h 1 (by decide))).pull
    (fun a => (slices 2 m 1 a 0,slices 2 m 1 a 1))
  · intro a ha
    change weight (2*m) a / 2 = weight m (slices 2 m 1 a 0)/2 + weight m (slices 2 m 1 a 1)/2
    rw [parity_weight hm]
    have h₁ := skew_even hm (by decide) (left_skew hm ha.1)
    have h₂ := skew_even hm (by decide) (right_skew hm ha.1)
    omega
  · intro a ha _
    have he := two_slices hm hz a ha.2
    exact ⟨⟨left_skew hm ha.1,he 0 (by decide)⟩,⟨right_skew hm ha.1,he 1 (by decide)⟩⟩
  · intro a _ _ hu
    apply small_slices (by decide) hm (Nat.coprime_one_right 2)
    intro i hi
    interval_cases i
    · exact hu.1
    · exact hu.2
  · intro a _ _ u _ _ he
    apply read_slices (by decide) hm (Nat.coprime_one_right 2)
    intro i hi
    interval_cases i
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he

theorem signed_fit (hn : 0 < n) (h3 : ¬3 ∣ n) (hz : IsPrimitiveRoot z (2*n))
    (b : ℕ) (hb : b ≤ 1) : Fits (signedGrid n b z) (signedSize n b) := by
  induction n using Nat.strong_induction_on generalizing z b with
  | h n ih =>
    by_cases hd : 2 ∣ n
    · have hm : 0 < n/2 := by omega
      have he : 2*(n/2) = n := by omega
      have hz' : IsPrimitiveRoot z (2*(2*(n/2))) := by rwa [he]
      have h₃ : ¬3 ∣ n/2 := fun h => h3 (dvd_trans h (Nat.div_dvd_of_dvd hd))
      have hi := ih (n/2) (by omega) hm h₃
        (show IsPrimitiveRoot (z^2) (2*(n/2)) from hz'.pow (by omega) rfl)
      suffices hh : Fits (signedGrid (2*(n/2)) b z) (signedSize (2*(n/2)) b) by rwa [he] at hh
      rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
      · exact signed_left hm h₃ hz'
      · exact signed_right hm hz' hi
    exact signed_odd hn hd h3 hz hb

end A60.Census
end

noncomputable section
namespace A60.Census
open Finset Grid Polynomial

open Checks EvenCase

variable {m n b N : ℕ} {S : AddSubgroup ℝ}

def tones (w : Fin m → Tone N S) : Space (Words.V (Fin m)) (Words.V (Fin m)) :=
  ⟨fun v => Words.freq w v = 0, Words.weight, fun v => ∀ i, (v i).natAbs ≤ 1,id⟩

theorem skew_ok (hn : m = (n-b)/2) (v : Words.V (Fin m)) :
    Skew n b (skew (n-b) v) := by
  constructor
  · intro i hi
    by_cases ht : i < m
    · rw [skew,dif_neg (by omega),dif_pos (by constructor <;> omega),skew,dif_pos ht]
      congr 2
      exact Fin.ext (by dsimp;omega)
    rw [skew,skew,dif_neg ht]
    by_cases h : n-b-1-i < m
    · rw [dif_pos h,dif_pos ⟨hi,h⟩,neg_neg]
    rw [dif_neg h,dif_neg (by omega),dif_neg (by omega),neg_zero]
  · intro i hi _
    rw [skew,dif_neg (by omega),dif_neg (by omega)]

theorem bands_fit (hN : N%2 = 1) (h3 : ¬3 ∣ N+1) (hb : b ≤ 1) :
    Fits (tones (evenList N b hN hb)) (permit (count N b) (b == 1) 3) := by
  let n := (N+1)/2
  have he : N+1 = 2*n := by unfold n;omega
  have hn : 0 < n := by omega
  have h₃ : ¬3 ∣ n := fun h => h3 (he.symm ▸ dvd_mul_of_dvd_right h 2)
  have hm : count N b = (n-b)/2 := by unfold count n;omega
  have hr : IsPrimitiveRoot (zeta N ^ 2) (2*n) := (primitive_zeta N).pow (by omega) (by omega)
  have hh := signed_fit hn h₃ hr b hb
  rw [signedSize,← hm] at hh
  apply hh.pull (skew (n-b))
  · intro v _
    change Words.weight v = Grid.weight n (skew (n-b) v)/2
    rw [skew_weight (by omega) (by omega)]
    omega
  · intro v hv _
    refine ⟨skew_ok hm v,?_⟩
    have ht := band_eval hN hb v
    rw [show Words.freq _ v = 0 from hv,Complex.ofReal_zero,eq_comm,mul_eq_zero] at ht
    exact ht.resolve_left (pow_ne_zero _ ((primitive_zeta N).ne_zero (by omega)))
  · intro v _ _ hu i
    have hx := hu i.val (by have := i.isLt;omega)
    rwa [skew,dif_pos i.isLt] at hx
  · intro v _ _ u _ _ h
    change readRow n (skew (n-b) v) = readRow n (skew (n-b) u) at h
    funext i
    have hx := read_eq.mp h i.val (by have := i.isLt;omega)
    rwa [skew,skew,dif_pos i.isLt,dif_pos i.isLt] at hx

theorem odd_fit (hN : N%2 = 0) (h3 : ¬3 ∣ N+1) :
    Fits (tones (oddList N)) (permit (N/2:ℕ) true 3) := by
  have he : N+1 = 2*(N/2)+1 := by omega
  have hr : IsPrimitiveRoot (zeta N ^ 2) (N+1) := (primitive_zeta N).pow (by omega) rfl
  have h := folded_odd (by omega) (by omega) h3 hr true
  have hh : Fits (folded (N+1) (zeta N ^ 2) true) (permit (N/2:ℕ) true 3) := by
    have ht : (N+1)/2 = N/2 := by omega
    rw [allowance,ht] at h
    exact ⟨h.zero,h.gap,h.units,fun k hk hk' => (h.count k hk hk').mono
      (fun _ hh => hh) (permit_mono _ (rank_bounds _).2 k)⟩
  apply hh.pull Words.mirror
  · intro v _
    change Words.weight v = Grid.weight (N+1) (Words.mirror v)/2
    rw [he,Words.mirror_weight]
    omega
  · intro v hv _
    constructor
    · rw [he]
      exact ⟨by simp [Words.mirror],fun i hi hi' => Words.mirror_symm v i hi hi'⟩
    · rw [vanishes,Words.odd_eval hN,show Words.freq _ v = 0 from hv,Complex.ofReal_zero]
  · intro v _ _ hu i
    have hx := hu (i.val+1) (by have := i.isLt;omega)
    rwa [Words.mirror_first] at hx
  · intro v _ _ u _ _ h
    change readRow (N+1) (Words.mirror v) = readRow (N+1) (Words.mirror u) at h
    funext i
    have hx := read_eq.mp h (i.val+1) (by have := i.isLt;omega)
    rwa [Words.mirror_first,Words.mirror_first] at hx

end A60.Census
end
