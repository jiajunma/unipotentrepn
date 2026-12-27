import CombUnipotent.Cartans.RealMatrixPacketSpace
import CombUnipotent.Cartans.FamilyCount

/-! # The Cartans of the matrix model as a single six-type packet -/

noncomputable section

namespace BMSZ.Theory.Packet
open scoped Classical ComplexConjugate Real

open Counting Counting.Cartans Counting.RealMatrix Orbit
variable (P : Packet)

/-- The table is built from the actual real Cartans and returning matrices.
This construction does not read an auxiliary table supplied with the packet. -/
def matrixTable : OrbitTable P.G :=
  if hb : P.s = .B then (P.oddCartans hb (P.oddData hb)).table
  else if hd : P.s = .D then (P.orientedCartans hd (P.evenData hd)).table
  else if hs : P.s = .C ∨ P.s = .M then (P.symplecticCartans hs (P.symplecticData hs)).table
  else (P.quaternionicCartans (P.quaternionicData
    (by cases h : P.s <;> simp_all))).table

def matrixCartans : Packet := { P with table := P.matrixTable }

theorem matrix_frames : P.matrixCartans.CartanFrames := by
  change Nonempty (P.matrixTable.Geometry P.withCartans.table)
  unfold matrixTable
  by_cases hb : P.s = .B
  · erw [dite_eq_left hb]
    exact P.odd_subgroup_frames hb (P.oddData hb)
  erw [dite_eq_right hb]
  by_cases hd : P.s = .D
  · erw [dite_eq_left hd]
    exact P.oriented_frames hd (P.evenData hd)
  erw [dite_eq_right hd]
  by_cases hs : P.s = .C ∨ P.s = .M
  · erw [dite_eq_left hs]
    exact P.symplectic_subgroup_frames hs (P.symplecticData hs)
  erw [dite_eq_right hs]
  exact P.quaternionic_subgroup_frames _

theorem matrix_representatives : P.matrixCartans.CartanRepresentatives :=
  P.matrixCartans.representatives_of_frames P.matrix_frames

theorem matrix_parameters : P.matrixCartans.CartanParameters :=
  P.matrixCartans.parameters_of_frames P.matrix_frames

theorem matrix_charts : P.matrixCartans.CartanCharts :=
  P.matrixCartans.charts_of_frames P.matrix_frames

theorem matrix_standard_iff : P.matrixCartans.Standard ↔ P.withCartans.Standard :=
  standard_of_frames P.matrix_frames

end BMSZ.Theory.Packet
