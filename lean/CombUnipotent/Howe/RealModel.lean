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

end BMSZ.Theory.GoodCoinvariant.Pair
