import CombUnipotent.Annihilator.AdjointHeight
import CombUnipotent.Annihilator.CyclicGrowth
import CombUnipotent.Annihilator.HalfDimension

/-!
# Top components without a growth or a height hypothesis

The root geometry in the highest weight application supplies an
auxiliary strictly positive direction. The cyclic inequality is
available for every filtered algebra with the PBW presentation.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable {R : B.Roots} {M : Fibre D.U} {v : M.V} {ν : B.Weight}
  (Q : R.Lattice) (hg : RootGeometry R) [L : BMSZ.LocalAssumptions.Lowering R]
  [A : BMSZ.LocalAssumptions.OrbitalSlices R]

include Q hg in
theorem half (h : R.Generates ν M v) (O : D.Orbit) (e : D.pbw.av M = O.variety) :
    DualSpace.dim (D.pbw.cyclic M v) = O.half := by
  letI : BMSZ.LocalAssumptions.NegativeHeight R := ⟨R.height_bound Q hg⟩
  letI : BMSZ.LocalAssumptions.CyclicEstimate D.pbw := ⟨D.pbw.cyclic_growth⟩
  exact R.half_dimension h O e

include Q hg in
theorem top_piece (h : R.Generates ν M v) (O : D.Orbit) (e : D.pbw.av M = O.variety)
    (X : Set (Dual ℂ D.L)) (hx : X ⊆ D.pbw.cyclic M v)
    (hc : closure X = X) (hi : DualSpace.Irreducible X)
    (he : DualSpace.dim X = DualSpace.dim (D.pbw.cyclic M v)) : B.Orbital O X := by
  letI : BMSZ.LocalAssumptions.NegativeHeight R := ⟨R.height_bound Q hg⟩
  letI : BMSZ.LocalAssumptions.CyclicEstimate D.pbw := ⟨D.pbw.cyclic_growth⟩
  exact R.orbital_piece h O e X hx hc hi he

end Flag.Roots
end BMSZ.Counting.Continuation.AV
