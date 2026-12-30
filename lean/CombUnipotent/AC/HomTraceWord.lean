import CombUnipotent.AC.HomPoints

/-! # Linear coordinates in the trace convention -/

noncomputable section

namespace BMSZ.AC.TypeA.HomSymbol

open Matrix Module
open scoped Classical
open Analysis.SectionTen.Moment
open Theory.Paper.JAMS Theory.Paper.JAMS.Quadratic
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}

/-- The coefficient of E_ij in the trace dual of a functional. -/
def coefficient (u : Coordinate (AxisSpace n)) (i j : Fin n) : ℂ :=
  u (Matrix.toLin' (Matrix.single j i (1 : ℂ)))

def traceLie (u : Coordinate (AxisSpace n)) : Family.linear.Lie n :=
  ∑ i, ∑ j, coefficient u i j • entry i j

def traceWord (u : Coordinate (AxisSpace n)) : Family.linear.U n :=
  ∑ i, ∑ j, coefficient u i j • generator i j

end BMSZ.AC.TypeA.HomSymbol
