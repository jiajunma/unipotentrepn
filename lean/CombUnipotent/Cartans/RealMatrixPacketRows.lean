import CombUnipotent.Cartans.RealMatrixPacketHighest

/-! # Deriving the two packet filtrations and the direct occurrence bound -/

noncomputable section

namespace BMSZ.Theory.Packet
open scoped Classical ComplexConjugate Real

open Counting Counting.Continuation Counting.JInduction Module Representation
open Counting.Continuation.Wall (Slice Grouped)
variable (P : Packet)

abbrev RealIndex (C : ∀ z, P.CellData (P.cells z) (P.attached z)) (z : P.C) := (C z).I

def passes (z : P.C) : Prop := P.allowed (P.attached z)

/-- The full basal coordinates, the simple matrices on its cells, and
the identification of the associated-variety subspace in those coordinates. -/
structure Rows where
  data : ∀ z, P.CellData (P.cells z) (P.attached z)
  b : Basis (Σ z, (data z).I) ℂ P.whole.V
  grouped : Grouped P.simple (realize P.whole) P.cells b (fun z ↦ (data z).realGraph.b)
  highest : P.Highest P.whole b
  attached : ∀ z, highest.label ⟨z,grouped.anchor z⟩ = P.attached z
  selected : Wall.Selected (realize P.whole) (realize P.cut) b
    (Wall.keep (P.RealIndex data) P.passes)

namespace Rows

variable {P} (D : P.Rows)

theorem label (i : Σ z, (D.data z).I) : D.highest.label i = P.attached i.1 :=
  (D.highest.cell_constant ((D.grouped.partition i ⟨i.1,D.grouped.anchor i.1⟩).mpr rfl)).trans
    (D.attached i.1)

include D in
theorem associated (z : P.C) : P.Associated (P.cells z) (P.attached z) :=
  D.highest.associated (D.grouped.slice z) (D.attached z) (D.data z)

include D in
theorem filtration : P.Filtration := by
  have hr := D.highest.comparison.walls.generates
  exact ⟨⟨D.grouped.total hr⟩,⟨D.grouped.cut hr P.passes D.selected⟩⟩

end Rows

end BMSZ.Theory.Packet
