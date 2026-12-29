import CombUnipotent.Howe.WeylMoment

/-!
# A transpose on the generated Weyl algebra

The assignment sending every letter to its product by the
imaginary unit reverses multiplication. Construct it using the
model comparison with the opposite algebra.
-/

noncomputable section
namespace BMSZ.Howe
open Module LinearMap
open scoped Classical

variable {E D : Type} [AddCommGroup E] [Module ℂ E] [Ring D] [Algebra ℂ D]
  {B : LinearMap.BilinForm ℂ E}

namespace CCR

variable (a : CCR B D) {n m : ℕ} {u v : D}

open MulOpposite

def opposite : CCR B Dᵐᵒᵖ where
  gen := (opLinearEquiv ℂ).toLinearMap.comp (Complex.I • a.gen)
  relation x y := by
    apply unop_injective
    change (Complex.I • a.gen y) * (Complex.I • a.gen x) -
      (Complex.I • a.gen x) * (Complex.I • a.gen y) = B x y • (1 : D)
    rw [smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,smul_smul,
      Complex.I_mul_I,smul_smul,Complex.I_mul_I,neg_one_smul,neg_one_smul,neg_sub_neg]
    exact a.relation _ _

variable [FiniteDimensional ℂ E] [Nontrivial D] (hB : B.Nondegenerate) (full : a.algebra = ⊤)

def oppositeMap (hB : B.Nondegenerate) (full : a.algebra = ⊤) : D →ₐ[ℂ] Dᵐᵒᵖ :=
  (a.opposite.algebra.val.comp (a.comparison a.opposite hB).toAlgHom).comp
    (a.allOperators full).symm.toAlgHom

def transpose (hB : B.Nondegenerate) (full : a.algebra = ⊤) : D →ₗ[ℂ] D :=
  (opLinearEquiv ℂ).symm.toLinearMap.comp (a.oppositeMap hB full).toLinearMap

include hB full

theorem transpose_gen (x : E) : a.transpose hB full (a.gen x) = Complex.I • a.gen x := by
  have h : (a.allOperators full).symm (a.gen x) = a.element x :=
    (a.allOperators full).symm_apply_eq.mpr rfl
  change unop (a.oppositeMap hB full (a.gen x)) = _
  rw [oppositeMap,AlgHom.comp_apply,AlgEquiv.toAlgHom_apply,h,AlgHom.comp_apply,
    AlgEquiv.toAlgHom_apply,a.comparison_element]
  rfl

theorem transpose_mul (u v : D) :
    a.transpose hB full (u*v) = a.transpose hB full v * a.transpose hB full u := by
  change unop (a.oppositeMap hB full (u*v)) = _
  rw [map_mul]
  rfl

theorem transpose_scalar (c : ℂ) :
    a.transpose hB full (c • (1 : D)) = c • (1 : D) := by
  change unop (a.oppositeMap hB full (c • 1)) = _
  rw [map_smul,map_one]
  rfl

end CCR
end BMSZ.Howe
