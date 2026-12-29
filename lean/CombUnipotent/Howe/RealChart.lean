import CombUnipotent.Howe.RealModel

/-! # Smooth objects specified in a chart of a real classical cover -/

namespace BMSZ.Theory.GoodCoinvariant
open Analysis.SectionTen.InductionStep ClassicalGroup

/-- The two directions on objects identify the smooth category in these coordinates.
The comparison specifies no composition series. -/
def Category.RealChart (C : Category) : Prop :=
  ∃ (S : ClassicalGroup) (d : S.CoverData) (i : S.G ≃* C.G),
    ∀ X, X ∈ C.cw ↔ Langlands.pull i.toMonoidHom X ∈ (smoothCategory d).cw

namespace Pair.RealModel

/-- The target condition in a real pair is an equivalence on objects. -/
theorem target_chart {Q : GoodCoinvariant.Pair} (h : Q.RealModel) :
  Q.target.RealChart := by
  obtain ⟨S, A, P, ⟨c⟩⟩ := h
  exact ⟨_, P.target, c.target, c.onTarget⟩

end Pair.RealModel
end BMSZ.Theory.GoodCoinvariant
