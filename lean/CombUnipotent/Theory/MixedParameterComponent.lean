import CombUnipotent.Theory.MixedParameterScalarSlots

/-! # The first component of the matrix Levi -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Flag
open Module LinearMap ClassicalSpace Orbit.Isotropic
variable {S : Stage} {P : Submodule ℂ S.V} (hp : Isotropic S.space P)
  (g : stabilizer S P)

  {q : Bool} {b : DualPart}

include hp in
theorem field_sign (e : q = quaternionic S.sig.kind) : JSquare q hp.real.op := by
  subst q
  exact (JSquare.of_classical (C := S.space) (InductionFrame.row_type S).square).restrict hp.real

theorem halved (e : quaternionic S.sig.kind = true) (n : finrank ℂ P = b.sum)
    (hp : Isotropic S.space P) : b.sum % 2 = 0 := by
  rw [← n]
  exact hp.even (InductionFrame.row_type S) e

/-- This uses the real basis or the quaternionic basis of P itself. -/
def linearCoordinates (e : q = quaternionic S.sig.kind) (n : finrank ℂ P = b.sum) :
    centralizing hp.real.op ≃* GLUnitary.Group q b := by
  cases q
  · exact Scalar.realMatrix (field_sign hp e) n
  · exact Scalar.quaternionMatrix (field_sign hp e) n (halved e.symm n hp)

def linearBlock (e : q = quaternionic S.sig.kind) (n : finrank ℂ P = b.sum) :
    stabilizer S P →* GLUnitary.Group q b :=
  (linearCoordinates hp e n).toMonoidHom.comp (restriction hp)

theorem linearBlock_eq (e : q = quaternionic S.sig.kind) (n : finrank ℂ P = b.sum) :
    (linearCoordinates hp e n).symm (linearBlock hp e n g) = restriction hp g :=
  (linearCoordinates hp e n).symm_apply_apply _

end Flag

end BMSZ.Theory.MixedParameter
