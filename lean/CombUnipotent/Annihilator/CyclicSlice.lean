import CombUnipotent.Annihilator.NegativeSpan
import CombUnipotent.Annihilator.TopPiece
import CombUnipotent.Annihilator.PositiveCone

/-! # Dimension and top components from a positive direction and the orbital slices -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


variable {M : Fibre D.U} {ν : B.Weight} {v : M.V}

theorem estimate (d : R.PositiveDirection) (h : R.Generates ν M v) :
    DualSpace.dim (D.pbw.av M) ≤ 2 * DualSpace.dim (D.pbw.cyclic M v) := by
  have : BMSZ.LocalAssumptions.Lowering R := ⟨R.lowered⟩
  have : BMSZ.LocalAssumptions.NegativeHeight R := ⟨R.height_of_positive d⟩
  have : BMSZ.LocalAssumptions.CyclicEstimate D.pbw := ⟨D.pbw.cyclic_growth⟩
  exact R.lower_dimension h

theorem top_from_slices [A : BMSZ.LocalAssumptions.OrbitalSlices R]
    (d : R.PositiveDirection) (h : R.Generates ν M v)
    (O : D.Orbit) (e : D.pbw.av M = O.variety)
    (X : Set (Dual ℂ D.L)) (hx : X ⊆ D.pbw.cyclic M v)
    (hc : closure X = X) (hi : DualSpace.Irreducible X)
    (he : DualSpace.dim X = DualSpace.dim (D.pbw.cyclic M v)) : B.Orbital O X := by
  have : BMSZ.LocalAssumptions.Lowering R := ⟨R.lowered⟩
  have : BMSZ.LocalAssumptions.NegativeHeight R := ⟨R.height_of_positive d⟩
  have : BMSZ.LocalAssumptions.CyclicEstimate D.pbw := ⟨D.pbw.cyclic_growth⟩
  exact R.orbital_piece h O e X hx hc hi he

end Flag.Roots
end BMSZ.Counting.Continuation.AV
