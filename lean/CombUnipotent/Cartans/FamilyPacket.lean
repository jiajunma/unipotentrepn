import CombUnipotent.Theory.Packet
import CombUnipotent.Cartans.FamilyTables
import CombUnipotent.Cartans.FamilyStabilizers

/-! # Cartan frame input and the representative theorem for each packet -/

noncomputable section

namespace BMSZ.Theory.Packet
open Counting Counting.Cartans Orbit
open scoped Classical

variable (P : Packet)

/-- Fix the coordinates of the Cartan table while preserving every other
piece of the packet, including the coherent modules and the evaluation. -/
def withCartans : Packet :=
  { P with table := finiteTable P.orbit P.i P.coordinates.ambient P.form }

/-- Geometric input only. Match the real parameters with the admissible
signed frames for the full cross group, compatibly with (4.6) on returning
elements. This condition has no reference to a source list. -/
def CartanFrames : Prop := Nonempty (P.table.Geometry P.withCartans.table)

theorem computed_frames : P.withCartans.CartanFrames :=
  ⟨OrbitTable.Geometry.refl P.withCartans.table⟩

theorem computed_parameters : P.withCartans.CartanParameters :=
  finite_parameters P.orbit P.i P.coordinates.ambient P.form

theorem computed_representatives : P.withCartans.CartanRepresentatives :=
  finite_representatives P.orbit P.i P.coordinates.ambient P.form

theorem computed_charts : P.withCartans.CartanCharts :=
  P.withCartans.charts_of_sources (P.withCartans.sources_of_parameters P.computed_parameters)

theorem parameters_of_frames (h : P.CartanFrames) : P.CartanParameters := by
  obtain ⟨E⟩ := h
  exact E.parameters P.computed_parameters

theorem representatives_of_frames (h : P.CartanFrames) : P.CartanRepresentatives :=
  P.representatives_iff.mpr (P.parameters_of_frames h)

theorem charts_of_frames (h : P.CartanFrames) : P.CartanCharts :=
  P.charts_of_sources (P.sources_of_parameters (P.parameters_of_frames h))

end BMSZ.Theory.Packet
