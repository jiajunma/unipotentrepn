import CombUnipotent.Cartans.RealMatrixToral

/-! # The forced zero weight for an odd-dimensional isometry algebra -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

variable {C : ClassicalSpace V} {X : End ℂ V}

theorem det_skew (h : X ∈ C.g) : LinearMap.det (-X) = LinearMap.det X := by
  let f := C.B.toDual C.nondegenerate
  have he : f.toLinearMap.comp ((-X).comp f.symm.toLinearMap) = X.dualMap := by
    apply LinearMap.ext
    intro y
    obtain ⟨v,rfl⟩ := f.surjective y
    apply LinearMap.ext
    intro w
    change f ((-X) (f.symm (f v))) w = f v (X w)
    rw [f.symm_apply_apply,LinearMap.neg_apply,map_neg,LinearMap.neg_apply]
    exact (neg_eq_iff_add_eq_zero.mpr (h v w))
  have hd := congrArg LinearMap.det he
  rwa [LinearMap.det_conj,LinearMap.det_dualMap] at hd

theorem zero_weight (h : X ∈ C.g) (hp : _root_.Odd (finrank ℂ V)) :
    X.HasEigenvalue 0 := by
  rw [hasEigenvalue_iff,eigenspace_zero,← LinearMap.det_eq_zero_iff_ker_ne_bot]
  have hd := det_skew h
  rw [show -X = (-1:ℂ) • X from (neg_one_smul ℂ X).symm,LinearMap.det_smul,hp.neg_one_pow,
    neg_one_mul] at hd
  exact neg_eq_self.mp hd

end BMSZ.Counting.RealMatrix.Regular
