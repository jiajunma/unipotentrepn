import CombUnipotent.Howe.ChartExact
import CombUnipotent.Theory.GoodTowerAtlas

/-! # Isomorphisms on a chart group -/

namespace BMSZ.Theory.GoodTower.Representatives
open BMSZ BMSZ.Theory BMSZ.Theory.GoodTower BMSZ.Theory.GoodCoinvariant
open BMSZ.Theory.Langlands (pull)

/-- Changing coordinates through a group isomorphism preserves and reflects topological equivariance. -/
theorem match_chart {G H : Type} [Group G] [Group H] (i : G ≃* H) (X Y : Action H) :
  Nonempty (Action.Match (pull i.toMonoidHom X) (pull i.toMonoidHom Y)) ↔
        Nonempty (Action.Match X Y) := by
  constructor
  · rintro ⟨m⟩
    refine ⟨⟨m.f, ?_, m.top, m.onto⟩⟩
    intro g
    obtain ⟨a, rfl⟩ := i.surjective g
    exact m.intertwines a
  · rintro ⟨m⟩
    exact ⟨⟨m.f, fun g ↦ m.intertwines (i g), m.top, m.onto⟩⟩

end BMSZ.Theory.GoodTower.Representatives
