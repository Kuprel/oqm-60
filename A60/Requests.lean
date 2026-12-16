import A60.Arithmetic

/-!
Representatives for cosine tests. The dependent sum uses the same count as
the orbital labels of FromAxioms.Hydrogen.card_orbitals. For each index i
there are i differences, i+1 sums and, optionally, the single.
-/
noncomputable section
namespace A60
variable {N m l : ℕ} {S : AddSubgroup ℝ}

abbrev Test (m l : ℕ) := Σ i : Fin m, Fin (2*i.val+1+l)

theorem count_tests (m l : ℕ) : Fintype.card (Test m l) = m^2+m*l := by
  simp only [Test, Fintype.card_sigma, Fintype.card_fin]
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    ring

/-- The last natural is a tag. 0 means difference, 1 sum, 2 single. -/
def testCode (p : Test m l) : ℕ × ℕ × ℕ :=
  if p.2.val < p.1.val then (p.1.val,p.2.val,0)
  else if p.2.val ≤ 2*p.1.val then (p.1.val,p.2.val-p.1.val,1)
  else (p.1.val,0,2)

theorem testCode_injective (hl : l ≤ 1) :
    Function.Injective (testCode : Test m l → _) := by
  rintro ⟨i,k⟩ ⟨j,r⟩ he
  have hv : i.val = j.val := by
    have e := congrArg Prod.fst he
    unfold testCode at e
    split_ifs at e <;> exact e
  obtain rfl := Fin.ext hv
  have ht : k.val = r.val := by
    simp only [testCode] at he
    split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> omega
  rw [Fin.ext ht]

theorem testCode_iff (hl : l ≤ 1) (i j t : ℕ) :
    (∃ p : Test m l, testCode p = (i,j,t)) ↔
      i < m ∧ ((t = 0 ∧ j < i) ∨ (t = 1 ∧ j ≤ i) ∨ (t = 2 ∧ j = 0 ∧ l = 1)) := by
  constructor
  · rintro ⟨⟨a,k⟩, he⟩
    simp only [testCode] at he
    split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> omega
  · rintro ⟨hi, ⟨rfl,hj⟩ | ⟨rfl,hj⟩ | ⟨rfl,rfl,rfl⟩⟩
    · exact ⟨⟨⟨i,hi⟩,⟨j,by dsimp; omega⟩⟩,by simp [testCode,hj]⟩
    · exact ⟨⟨⟨i,hi⟩,⟨i+j,by dsimp; omega⟩⟩,by
        simp [testCode, show i+j ≤ 2*i by omega]⟩
    · exact ⟨⟨⟨i,hi⟩,⟨2*i+1,by dsimp; omega⟩⟩,by
        simp [testCode,show ¬2*i+1 < i by omega]⟩

theorem full_count (N : ℕ) :
    Fintype.card (Test (N/2) (N%2)) = N^2/4 := by
  rw [count_tests]
  have hh : N = 2*(N/2) + N%2 := by omega
  have hsq : N^2 = 4*((N/2)^2 + N/2*(N%2)) + (N%2)^2 := by
    calc
      N^2 = (2*(N/2) + N%2)^2 := congrArg (fun a : ℕ => a^2) hh
      _ = _ := by ring
  rcases (show N%2=0 ∨ N%2=1 by omega) with h|h <;> rw [h] at hsq ⊢ <;>
    norm_num at hsq ⊢ <;> omega

def request (w : Fin m → Tone N S) (p : Test m l) : Tone N S :=
  if h : p.2.val < p.1.val then (w p.1).sub (w ⟨p.2.val, by omega⟩)
  else if h' : p.2.val ≤ 2*p.1.val then (w p.1).add (w ⟨p.2.val-p.1.val, by omega⟩)
  else w p.1

def requested (d a s : ℚ) (p : Test m l) : ℚ :=
  if p.2.val < p.1.val then d else if p.2.val ≤ 2*p.1.val then a else s

variable {w : Fin m → Tone N S} {d a s T : ℚ} {r : Recipe N S}

structure Requests (w : Fin m → Tone N S) (l : ℕ) (d a s : ℚ)
    (b : Block (Test m l) S) : Prop where
  diff : ∀ i j, i ≠ j → b.Hit ((w i).freq - (w j).freq) d
  plus : ∀ i j, b.Hit ((w i).freq + (w j).freq) a
  single : 0 < l → ∀ i, b.Hit (w i).freq s

theorem request_table
    (hc : RationalChecks (request w : Test m l → _) (requested d a s) r T)
    (hr : ∀ t, 0 ≤ r.eval t) : Requests w l d a s (hc.toBlock hr) := by
  let b := hc.toBlock hr
  have dif (i j : Fin m) (h : j < i) : b.Hit ((w i).freq - (w j).freq) d := by
    have hlt : j.val < i.val := h
    refine Or.inr ⟨⟨i, ⟨j.val, by omega⟩⟩, Or.inl ?_, ?_⟩ <;>
      simp [b, RationalChecks.toBlock, request, requested, hlt, Tone.sub]
  have pos (i j : Fin m) (h : j ≤ i) : b.Hit ((w i).freq + (w j).freq) a := by
    have hle : j.val ≤ i.val := h
    refine Or.inr ⟨⟨i, ⟨i.val+j.val, by omega⟩⟩, Or.inl ?_, ?_⟩ <;>
      simp [b, RationalChecks.toBlock, request, requested, show ¬i.val+j.val < i.val by omega,
        show i.val+j.val ≤ 2*i.val by omega, Tone.add]
  constructor
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · simpa only [neg_sub] using (dif j i h).neg
    · exact dif i j h
  · intro i j
    rcases le_total j i with h | h
    · exact pos i j h
    · rw [add_comm]
      exact pos j i h
  · intro hl i
    refine Or.inr ⟨⟨i, ⟨2*i.val+1, by omega⟩⟩, Or.inl ?_, ?_⟩ <;>
      simp [RationalChecks.toBlock, request, requested,
        show ¬2*i.val+1 < i.val by omega]

end A60
