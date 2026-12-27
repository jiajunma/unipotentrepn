import CombUnipotent.MYD.ThetaCoeffSurvival

/-! # Sharp bound for the first-column signature -/

namespace BMSZ.Orbit.SYD
open BMSZ.Analysis
variable {s : Kind} {E : SYD} {xs : DualPart} {a : Signs} {m : ℕ}

/-- An ordinary free row can put its whole multiplicity in one column
sign. The other row condition splits its multiplicity equally. -/
def headBound (s : Kind) (m : ℕ) : ℕ := if oddFree s then m else m/2

/-- Sum the row bounds from the successive differences in column heights. -/
def fcBound (s : Kind) : DualPart → ℕ
  | [] => 0
  | x :: xs => headBound s (x-first xs) + fcBound s.dual xs

theorem headBound_spec (hr : quaternionic s = false) (ha : RowOK s a)
    (hm : a.1 + a.2 = m) :
    let c := headBound s m
    c ≤ m ∧ a.1 ≤ c ∧ a.2 ≤ c ∧ RowOK s (c,m-c) ∧ RowOK s (m-c,c) := by
  cases ho : oddFree s <;> simp [RowOK,ho,hr,headBound] at ha ⊢ <;> omega

/-- Both coordinate bounds are attained, possibly by different signed
diagrams. A single diagram witnessing feasibility suffices. -/
theorem fcBound_spec (hr : quaternionic s = false) (he : Typed s E) (hs : HasShape E xs) :
    (fc E).1 ≤ fcBound s xs ∧ (fc E).2 ≤ fcBound s xs ∧
      (∃ F, Typed s F ∧ HasShape F xs ∧ (fc F).1 = fcBound s xs) ∧
      (∃ G, Typed s G ∧ HasShape G xs ∧ (fc G).2 = fcBound s xs) := by
  induction xs generalizing E s with
  | nil =>
    have hp := Quaternionic.point_of_no_rows (Quaternionic.shape_step.mp hs).1
    rw [(fc_sig_congr hp).1]
    exact ⟨le_rfl,le_rfl,⟨[],trivial,fun _ ↦ rfl,rfl⟩,⟨[],trivial,fun _ ↦ rfl,rfl⟩⟩
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := Quaternionic.shape_step.mp hs
    simp only [List.tail_cons] at ht
    obtain ⟨hp,hq,⟨F,hF,hxF,hpF⟩,⟨G,hG,hxG,hqG⟩⟩ :=
      ih (by rwa [quaternionic_dual]) he.tail ht
    have hy := (Quaternionic.shape_step.mp ht).1
    rw [first_cons,rows_split E] at hx
    let m := x-first xs
    have hm : (hd E).1 + (hd E).2 = m := by dsimp [m]; omega
    let c := headBound s m
    obtain ⟨hc,h₁,h₂,ha,hb⟩ := headBound_spec hr he.head hm
    rw [fcBound,← (fc_sig_congr (point_pad E)).1,fc]
    refine ⟨Nat.add_le_add h₁ hq,Nat.add_le_add h₂ hp,
      ⟨(c,m-c) :: G,⟨ha,hG⟩,?_,?_⟩,⟨(m-c,c) :: F,⟨hb,hF⟩,?_,?_⟩⟩
    · apply Quaternionic.shape_step.mpr
      refine ⟨?_,hxG⟩
      have hg := (Quaternionic.shape_step.mp hxG).1
      rw [rows,first_cons]
      dsimp only [c]; omega
    · rw [fc,hqG]
    · apply Quaternionic.shape_step.mpr
      refine ⟨?_,hxF⟩
      have hf := (Quaternionic.shape_step.mp hxF).1
      rw [rows,first_cons]
      dsimp only [c]; omega
    · rw [fc,hpF]

/-- Adding 2k rows in a balanced first group raises the bound by k. -/
theorem fcBound_addFirst (ho : oddFree s = false) (hp : xs.SortedGE) (k : ℕ) :
    fcBound s (DualPart.addFirst (2*k) xs) = k + fcBound s xs := by
  cases xs with
  | nil =>
    simp only [DualPart.addFirst,fcBound]
    split
    · rw [fcBound]; omega
    · simp [fcBound,headBound,ho]
  | cons x xs =>
    have hl := (sorted_cons.mp hp).1
    rw [DualPart.addFirst_cons,fcBound,fcBound]
    simp only [headBound,ho,Bool.false_eq_true,ite_false]
    omega

end BMSZ.Orbit.SYD
