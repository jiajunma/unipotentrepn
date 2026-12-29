import CombUnipotent.Howe.AtlasTransport

/-! # Extension to a shared label type -/

namespace BMSZ.Theory.GoodTower.Representatives
open BMSZ BMSZ.Theory BMSZ.Theory.GoodTower BMSZ.Theory.GoodCoinvariant
open BMSZ.Theory.Langlands (pull)
open BMSZ.Theory.GoodTower.Representatives

/-- Each attached label recovers the same action and topology on the chart group. -/
theorem extend_chart {G H α β : Type} [Group G] [Group H] (P : α → Action G)
    (i : G ≃* H) (j : α → β) (hj : Function.Injective j)
    (r : β → Action H) (a : α) :
  pull i.toMonoidHom
        (Function.extend j (fun x ↦ pull i.symm.toMonoidHom (P x)) r (j a)) = P a := by
  rw [hj.extend_apply]
  exact undo_chart i.symm (P a)

end BMSZ.Theory.GoodTower.Representatives
