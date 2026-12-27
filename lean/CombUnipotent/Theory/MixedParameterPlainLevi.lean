import CombUnipotent.Theory.MixedParameterMatrixLevi

/-! # The Levi projection in ordinary real and quaternionic coordinates -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Flag
open Module LinearMap ClassicalSpace
variable {T : Tower} {C : Charts T} {s : Kind} {z w : Signs} {S R : Stage}
  {P : Submodule ℂ S.V} (hp : Isotropic S.space P) {q : Bool} {b : DualPart}
  (u : Position C S s z) (v : Position C R s w)
  (o : hp.adapted.space.gradingSignature = R.signs)
  (e : q = quaternionic S.sig.kind) (n : finrank ℂ P = b.sum)
  (d : R.toClassicalGroup.CoverData) (hs : s ≠ .M)


def plainLevi : parabolic u P →* GLUnitary.Group q b × T.G s w :=
  ((MulEquiv.refl _).prodCongr (matrixEquiv v d hs).symm).toMonoidHom.comp
    ((matrixLevi hp (u.kind.trans v.kind.symm) o e n).comp (projected u P))

theorem plain_onto : Function.Surjective (plainLevi hp u v o e n d hs) :=
  ((MulEquiv.refl _).prodCongr (matrixEquiv v d hs).symm).surjective.comp
    ((matrix_onto hp _ o e n).comp (projected_onto u P))

variable (a : parabolic u P)

theorem plain_axis (x : P) :
    (((linearCoordinates hp e n).symm (plainLevi hp u v o e n d hs a).1).val x).val =
      (projection u a.val).val x := by
  change (((linearCoordinates hp e n).symm (linearBlock hp e n (projected u P a))).val x).val = _
  rw [linearBlock_eq]
  rfl

theorem plain_residual :
    projection v (plainLevi hp u v o e n d hs a).2 =
      remainder hp (u.kind.trans v.kind.symm) o (projected u P a) :=
  (matrixEquiv v d hs).apply_symm_apply _

theorem plain_det :
    (projection v (plainLevi hp u v o e n d hs a).2).val.toLinearMap.det =
      (projection u a.val).val.toLinearMap.det := by
  rw [plain_residual,remainder_det]
  rfl

end Flag

end BMSZ.Theory.MixedParameter
