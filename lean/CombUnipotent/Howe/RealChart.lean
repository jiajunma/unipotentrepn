import CombUnipotent.Howe.RealModel

/-! # Smooth objects specified in a chart of a real classical cover -/

namespace BMSZ.Theory.GoodCoinvariant
open Analysis.SectionTen.InductionStep ClassicalGroup

/-- The two directions on objects identify the smooth category in these coordinates.
The comparison specifies no composition series. -/
def Category.RealChart (C : Category) : Prop :=
  ∃ (S : ClassicalGroup) (d : S.CoverData) (i : S.G ≃* C.G),
    ∀ X, X ∈ C.cw ↔ Langlands.pull i.toMonoidHom X ∈ (smoothCategory d).cw

end BMSZ.Theory.GoodCoinvariant
