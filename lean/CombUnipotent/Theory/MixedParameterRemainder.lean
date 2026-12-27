import CombUnipotent.Theory.MixedParameterChangeGroup

/-! # The second Levi block in the coordinates of the residual stage -/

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
  {R : Stage} (f : S.sig.kind = R.sig.kind)
  (o : hp.adapted.space.gradingSignature = R.signs)

include f o in
theorem match_middle :
    ∃ e : Isotropic.middle S.space P ≃ₗ[ℂ] R.V, CartanIso hp.adapted.space R.space e := by
  have r := hp.adapted.row (InductionFrame.row_type S)
  rw [f] at r
  have s := InductionFrame.row_type R
  exact (cartan_classification (r.sign.trans s.sign.symm) (r.eq_dot.trans s.eq_dot.symm)).mpr
    (o.trans R.native.matched.signature.symm)

def remainderBasis : Isotropic.middle S.space P ≃ₗ[ℂ] R.V := (match_middle hp f o).choose

theorem remainder_iso : CartanIso hp.adapted.space R.space (remainderBasis hp f o) :=
  (match_middle hp f o).choose_spec

def remainderCoordinates : hp.adapted.space.realGroup ≃* R.space.realGroup :=
  groupEquiv (remainder_iso hp f o).toPreserves

def remainder : stabilizer S P →* R.space.realGroup :=
  (remainderCoordinates hp f o).toMonoidHom.comp (coreAction hp)

def quotientBasis : Orbit.Levi.Middle P (S.space.B.orthogonal P) ≃ₗ[ℂ] R.V :=
  hp.middleEquiv.symm.trans (remainderBasis hp f o)

theorem quotient_action (x : Orbit.Levi.Middle P (S.space.B.orthogonal P)) :
    quotientBasis hp f o (Orbit.Levi.quotientEnd (T := g.val.val.toLinearMap)
      (stable g) (perp g) x) = (remainder hp f o g).val (quotientBasis hp f o x) := by
  obtain ⟨y,rfl⟩ := hp.middleEquiv.surjective x
  rw [← core_map hp g,quotientBasis,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  exact (group_apply (remainder_iso hp f o).toPreserves (coreAction hp g) y).symm

theorem remainder_det : (remainder hp f o g).val.toLinearMap.det = g.val.val.toLinearMap.det :=
  (group_det (remainder_iso hp f o).toPreserves (coreAction hp g)).trans (core_det hp g)

end Flag

end BMSZ.Theory.MixedParameter
