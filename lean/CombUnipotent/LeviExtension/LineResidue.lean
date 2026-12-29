import CombUnipotent.LeviExtension.ColumnLocal
import CombUnipotent.LeviExtension.ColumnChart

/-! # Residues in compact coordinates -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
namespace Columns
open Polynomial

attribute [local instance] origin_prime

theorem denominator (q : origin.primeCompl) : IsUnit (evalRingHom (0 : ℂ) q.val) :=
  isUnit_iff_ne_zero.mpr q.prop

/-- Evaluation at the selected point, extended to its local ring. -/
def residue : Scalars →+* ℂ := IsLocalization.lift denominator

theorem residue_poly (p : ℂ[X]) : residue (coeffMap p) = p.eval 0 :=
  IsLocalization.lift_eq denominator p

theorem residue_parameter : residue parameter = 0 := by
  rw [parameter,residue_poly,eval_X]

theorem residue_scalar (c : ℂ) : residue (algebraMap ℂ Scalars c) = c := by
  rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] Scalars]
  exact (residue_poly (C c)).trans (eval_C)

def residueLinear : Scalars →ₗ[ℂ] ℂ where
  toFun := residue
  map_add' := map_add residue
  map_smul' c r := by
    rw [Algebra.smul_def,map_mul,residue_scalar]
    rfl

theorem residue_at_point (p : Plane) :
    residue (coeffMap (atFibre p)) = MvPolynomial.eval ![1,0] p :=
  (residue_poly _).trans (eval_fibre p 0)

end Columns
end BMSZ.Theory.LeviExtension
