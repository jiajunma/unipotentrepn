import CombUnipotent.Cartans.RealMatrixChamberGiven

/-! # A chamber model of every matrix Cartan in the packet -/

noncomputable section

namespace BMSZ.Theory.Packet
open scoped Classical ComplexConjugate Real

open Counting Counting.Cartans Counting.RealMatrix Orbit
variable (P : Packet)

open OrbitTable.ChamberModel

def chambers : P.matrixTable.Chambers := by
  unfold matrixTable
  by_cases hb : P.s = .B
  · erw [dite_eq_left hb]
    exact givenB P.orbit P.coordinates.ambient P.form hb (P.oddData hb)
  erw [dite_eq_right hb]
  by_cases hd : P.s = .D
  · erw [dite_eq_left hd]
    exact givenD P.orbit P.coordinates.ambient P.form hd (P.evenData hd)
  erw [dite_eq_right hd]
  by_cases hs : P.s = .C ∨ P.s = .M
  · erw [dite_eq_left hs]
    exact givenSp P.coordinates.ambient (P.symplecticData hs)
  erw [dite_eq_right hs]
  exact givenQ P.orbit P.coordinates.ambient P.form P.i
    (P.quaternionicData (by cases h : P.s <;> simp_all))

end BMSZ.Theory.Packet
