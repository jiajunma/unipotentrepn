import CombUnipotent.Annihilator.ChamberDirection
import CombUnipotent.Annihilator.CyclicSlice
import CombUnipotent.Annihilator.OrbitTerm

/-! # The growth and leading-term reductions for all complex highest weights -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


theorem height_all : R.HeightBound := R.height_of_positive R.positive_cartan

variable {ν : B.Weight} {M : Fibre D.U} {v : M.V}

theorem dimension_bound (h : R.Generates ν M v) :
    DualSpace.dim (D.pbw.av M) ≤ 2 * DualSpace.dim (D.pbw.cyclic M v) :=
  R.estimate R.positive_cartan h

theorem equality_of_slices [A : BMSZ.LocalAssumptions.OrbitalSlices R]
    (h : R.Generates ν M v) (O : D.Orbit) (e : D.pbw.av M = O.variety) :
    DualSpace.dim (D.pbw.cyclic M v) = O.half := by
  obtain ⟨hd,_,hs⟩ := A.slices O
  apply le_antisymm
  · exact (DualSpace.dim_mono (R.cyclic_slice ν _ h.1 O e)).trans hs.le
  have he := R.dimension_bound h
  rw [e,← LieData.Orbit.dimension,hd] at he
  omega

theorem first_of_slices [A : BMSZ.LocalAssumptions.OrbitalSlices R]
    [G : BMSZ.LocalAssumptions.GradedTerms R]
    (h : R.Generates ν M v) (hv : v ≠ 0) (O : D.Orbit) (e : D.pbw.av M = O.variety) :
    FirstIn B (R.denominator (R.profile M)) (R.degreeOf O) (R.gamma O) :=
  R.first_orbital R.positive_cartan R.lowered h hv O e

end Flag.Roots
end BMSZ.Counting.Continuation.AV
