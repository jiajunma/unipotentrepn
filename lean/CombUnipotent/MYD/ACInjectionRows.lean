import CombUnipotent.MYD.SharpTailRecovery

/-! # Four equal rows at a distinguished starting position -/

namespace DualPart
open BMSZ.Orbit
variable {dp : DualPart} {x y : ℕ} {b : Bool} {γ δ : RootType}

/-- No four consecutive positive rows have the same length. -/
def NoFour (dp : DualPart) : Prop :=
  ∀ i : ℕ, 0 < i → row dp i = row dp (i+3) → row dp i = 0

/-- Test only four-row blocks starting at a distinguished pair. -/
def PairGap (dp : DualPart) (γ : RootType) : Prop :=
  ∀ j, row dp (γ.pairStart j) = row dp (γ.pairStart j + 3) → row dp (γ.pairStart j) = 0

theorem NoFour.pairGap (hn : NoFour dp) (γ : RootType) : PairGap dp γ := by
  intro j
  exact hn _ (by cases γ <;> simp [RootType.pairStart])

theorem PairGap.of_ordinary (hh : PairGap dp γ) (he : ordinary γ = ordinary δ) :
    PairGap dp δ := by
  have h : γ.pairStart = δ.pairStart := by
    cases γ <;> cases δ <;> first | rfl | simp [ordinary] at he
  intro j; rw [← h]; exact hh j

theorem PairGap.tail (hh : PairGap (x :: dp) γ) (h : OrbitInput (x :: dp) γ)
    (hl : γ.IsLiftFrom δ) : PairGap dp δ := by
  intro j
  have hp : 0 < δ.pairStart j := by cases δ <;> simp [RootType.pairStart]
  have h₁ := row_tail (x :: dp) hp
  have h₂ := row_tail (x :: dp) (Nat.succ_pos _) (i := δ.pairStart j + 3)
  rw [h.regular,List.tail_cons] at h₁ h₂
  rw [h₁,h₂]
  obtain ⟨i,hi⟩ : ∃ i, δ.pairStart j + 1 = γ.pairStart i := by
    rcases hl with rfl|rfl
    · cases γ <;> simp only [RootType.pairStart,RootType.dualDescent] <;>
        first | exact ⟨j,by omega⟩ | exact ⟨j+1,by omega⟩
    · cases δ <;> simp only [RootType.pairStart,RootType.dualDescent] <;>
        first | exact ⟨j,by omega⟩ | exact ⟨j+1,by omega⟩
  rw [show δ.pairStart j + 3 + 1 = γ.pairStart i + 3 by omega,hi]
  exact hh i

theorem PairGap.rest (hh : PairGap (x :: y :: dp) (bdLabel b))
    (h : OrbitInput (x :: y :: dp) (bdLabel b)) : PairGap dp (bdLabel b) :=
  (hh.tail h (.inl rfl)).tail h.tail (.inr rfl)

theorem PairGap.tailGap (hh : PairGap dp (bdLabel b)) : TailGap dp := by
  by_contra hn
  obtain ⟨he,hp⟩ := (no_tailGap_iff dp).mp hn
  have ha := hh 0
  rw [show (bdLabel b).pairStart 0 = 2 by cases b <;> rfl] at ha
  exact hp.ne' (he.symm.trans (ha he))

theorem PairGap.cm (hh : PairGap dp γ) (h : OrbitInput dp γ) (hm : γ = .C ∨ γ = .M) :
    PairGap dp.tail (bdLabel (decide (γ = .M))) := by
  rw [← cm_bd_eq hm]
  cases dp with
  | nil => intro j; simp [row,h.regular]
  | cons x dp => exact hh.tail h (.inl rfl)

end DualPart
