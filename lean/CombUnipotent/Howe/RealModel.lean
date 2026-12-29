import CombUnipotent.Analysis.NativePair
import CombUnipotent.Howe.ChangeGroups

/-! # Real classical coordinates of a pair of smooth categories -/

namespace BMSZ.Theory.GoodCoinvariant.Pair
open Analysis.SectionTen.InductionStep ClassicalGroup

/-- The source and target charts, the oscillator comparison and the specified
directions of pullback on the two categories. The source need only be a
subcategory. The target comparison must also reflect membership. -/
def RealModel (Q : Pair) : Prop :=
  ∃ (S A : ClassicalGroup) (P : SchrödingerPair S A), Nonempty (Coordinates P.howePair Q)

namespace RealModel

/-- The original pair realizes itself in its given coordinates. -/
theorem native {S A : ClassicalGroup} (P : SchrödingerPair S A) :
  P.howePair.RealModel := by
  exact ⟨S, A, P, ⟨{
    source := MulEquiv.refl _
    target := MulEquiv.refl _
    e := ContinuousLinearEquiv.refl ℂ _
    oscillator := fun _ _ _ ↦ rfl
    onSource := fun _ hx ↦ hx
    onTarget := fun _ ↦ Iff.rfl
  }⟩⟩

end RealModel
end BMSZ.Theory.GoodCoinvariant.Pair
