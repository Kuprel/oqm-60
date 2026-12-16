import A60.PentadMargin

/-! Unconditional path laws outside the identified interactions. -/

namespace A60
open Checks
variable {N q : ℕ}

/-- The current remaining moduli. These divisibilities are properties of
    the proof split. They are not additional obstructions to mixing. -/
def Interaction (q : ℕ) : Prop := 35 ∣ q ∨
  ((3 ∣ q ∨ 5 ∣ q ∨ 7 ∣ q) ∧ (11 ∣ q ∨ 13 ∣ q ∨ 17 ∣ q ∨ 19 ∣ q))

theorem apart_of_exclusion {p : ℕ}
    (h : ¬ Interaction q)
    (hs : 3 ∣ q ∨ 5 ∣ q ∨ 7 ∣ q)
    (h3 : 3 ∣ q → p = 3) (h5 : 5 ∣ q → p = 5) (h7 : 7 ∣ q → p = 7) :
    Grid.Apart p q := by
  have hh : ¬(11 ∣ q ∨ 13 ∣ q ∨ 17 ∣ q ∨ 19 ∣ q) := fun hd => h (Or.inr ⟨hs,hd⟩)
  intro l hl hd
  by_cases hm : 21 ≤ l
  · exact Or.inr (Or.inr hm)
  have he : l = 2 ∨ l = 3 ∨ l = 5 ∨ l = 7 ∨ l = 11 ∨ l = 13 ∨ l = 17 ∨ l = 19 := by
    interval_cases l <;> first | decide | norm_num at hl
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (h3 hd).symm)
  · exact Or.inr (Or.inl (h5 hd).symm)
  · exact Or.inr (Or.inl (h7 hd).symm)
  · exact (hh (Or.inl hd)).elim
  · exact (hh (Or.inr (Or.inl hd))).elim
  · exact (hh (Or.inr (Or.inr (Or.inl hd)))).elim
  · exact (hh (Or.inr (Or.inr (Or.inr hd)))).elim

theorem Grid.Apart.restrict {p k : ℕ} (h : Apart p q) (hk : k ∣ q) : Apart p k :=
  fun l hl hd => h l hl (dvd_trans hd hk)

theorem Grid.Apart.odd {p k : ℕ} (h : Apart p q) (hk : k ∣ q) (he : ¬2 ∣ q) :
    Isolated p k := by
  intro l hl hd
  exact (h.restrict hk l hl hd).resolve_left (by rintro rfl;exact he (dvd_trans hd hk))

theorem handle_five (hd : 5 ∣ N+1) (h : Grid.Apart 5 (N+1)) : Valid N := by
  by_cases he : 2 ∣ N+1
  · obtain ⟨k,hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 5) he hd
    exact Pentads.five_valid (by rw [hk,mul_assoc] : N+1 = 2*(5*k)) (h.restrict ⟨_,hk.trans (mul_comm _ _)⟩)
  obtain ⟨k,hk⟩ := hd
  exact Fives.five_valid hk (by omega) (h.odd ⟨_,hk.trans (mul_comm _ _)⟩ he)

theorem handle_seven (hd : 7 ∣ N+1) (h : Grid.Apart 7 (N+1)) : Valid N := by
  by_cases he : 2 ∣ N+1
  · obtain ⟨k,hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 7) he hd
    exact Bands.seven_valid (by rw [hk,mul_assoc] : N+1 = 2*(7*k)) (h.restrict ⟨_,hk.trans (mul_comm _ _)⟩)
  obtain ⟨k,hk⟩ := hd
  exact seven_valid hk (by omega) (h.odd ⟨_,hk.trans (mul_comm _ _)⟩ he)

end A60

namespace A60
open Checks
variable {N q : ℕ}

theorem outside_valid (ha : Admissible (N+1)) (h : ¬Interaction (N+1)) : Valid N := by
  by_cases ht : N ≤ 18
  · exact Base.through_eighteen ha ht
  obtain ⟨_,h6,h15,h21⟩ := ha
  have h35 : ¬35 ∣ N+1 := fun hh => h (Or.inl hh)
  by_cases h3 : 3 ∣ N+1
  · have h2 : ¬2 ∣ N+1 := fun hd =>
      h6 ⟨(show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd hd h3,by omega⟩
    have hh : Grid.Apart 3 (N+1) := apart_of_exclusion h (Or.inl h3) (fun _ => rfl)
      (fun hd => (h15 ((show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd h3 hd)).elim)
      (fun hd => (h21 ((show Nat.Coprime 3 7 by decide).mul_dvd_of_dvd_of_dvd h3 hd)).elim)
    have he : N = 6*(N/6)+2 := by omega
    apply Triples.triples_valid he (by omega)
    exact hh.odd ⟨3,by omega⟩ h2
  by_cases h5 : 5 ∣ N+1
  · exact handle_five h5 (apart_of_exclusion h (Or.inr (Or.inl h5))
      (fun hd => (h3 hd).elim) (fun _ => rfl)
      (fun hd => (h35 ((show Nat.Coprime 5 7 by decide).mul_dvd_of_dvd_of_dvd h5 hd)).elim))
  by_cases h7 : 7 ∣ N+1
  · exact handle_seven h7 (apart_of_exclusion h (Or.inr (Or.inr h7))
      (fun hd => (h3 hd).elim) (fun hd => (h5 hd).elim) (fun _ => rfl))
  apply Base.coprime_valid (by omega)
  rw [show 105 = 3*(5*7) by decide,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
  exact ⟨((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr h3).symm,
    ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h5).symm,
    ((show Nat.Prime 7 by decide).coprime_iff_not_dvd.mpr h7).symm⟩

theorem outside_law (ha : Admissible (N+1)) (h : ¬Interaction (N+1)) : SmallLaw N :=
  (uniform_of_valid (outside_valid ha h)).compress

theorem outside_suffices (hn : 2 ≤ N) (hc : NoCollision N) (h : ¬Interaction (N+1)) :
    SmallLaw N := outside_law (hc.admissible hn) h

theorem through_31 (hn : 2 ≤ N) (ht : N ≤ 31) (hc : NoCollision N) : SmallLaw N := by
  apply outside_suffices hn hc
  unfold Interaction
  omega

theorem path67 : SmallLaw 67 := by
  exact outside_law (by unfold Admissible;decide) (by unfold Interaction;decide)

theorem path68 : SmallLaw 68 := Triples.path68

def Remaining : Prop := ∀ N, Admissible (N+1) → Interaction (N+1) → Valid N

theorem arithmetic_iff_remaining : ArithmeticGoal ↔ Remaining := by
  refine ⟨fun h N ha _ => h N ha,?_⟩
  intro h N ha
  by_cases he : Interaction (N+1)
  · exact h N ha he
  exact outside_valid ha he

end A60
