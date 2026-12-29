import CombUnipotent.Theory.JAMSAutomorphisms
import CombUnipotent.Theory.JAMSCoverProjection
import CombUnipotent.Theory.JAMSExponential

/-! # Adjoint action pulled back to the determinant cover -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Equip an arbitrary complex invertible matrix with the zero-form equation. -/
def linearUnit (n : ℕ) : (Mat n)ˣ →* Family.linear.fullGroup n where
  toFun g := ⟨g, linear_full_group g⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

/-- The adjoint action pulled back to the determinant cover. -/
def coveredAction (n : ℕ) :
    detCover n →* (Family.linear.U n ≃ₐ[ℂ] Family.linear.U n) :=
  (Family.linear.fullAction n).comp ((linearUnit n).comp (detProjection n))

end BMSZ.Theory.Paper.JAMS.Family
