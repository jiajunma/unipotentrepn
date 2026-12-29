import CombUnipotent.Homogeneous.LiftFrame
import CombUnipotent.Homogeneous.UniformOpen

/-! # Pairs of points as maps on the tensor product -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {A B K L : Type*} [CommRing A] [CommRing B] [Field K] [Field L]
variable {C R : Type*} [CommRing C] [CommRing R] [Algebra K A] [Algebra K B]
  [Algebra K C] [Algebra K R] [Algebra K L]

/-- Evaluate a polynomial in two sets of coordinates. -/
def pairEval (x : B →ₐ[K] R) (y : C →ₐ[K] R) : B ⊗[K] C →ₐ[K] R :=
  Algebra.TensorProduct.lift x y (fun _ _ ↦ Commute.all _ _)

theorem pair_tmul (x : B →ₐ[K] R) (y : C →ₐ[K] R) (b : B) (c : C) :
    pairEval x y (b ⊗ₜ[K] c) = x b * y c :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

theorem pair_left (x : B →ₐ[K] R) (y : C →ₐ[K] R) :
    (pairEval x y).comp Algebra.TensorProduct.includeLeft = x :=
  Algebra.TensorProduct.lift_comp_includeLeft _ _ _

theorem pair_right (x : B →ₐ[K] R) (y : C →ₐ[K] R) :
    (pairEval x y).comp Algebra.TensorProduct.includeRight = y := by
  ext c
  simp only [AlgHom.comp_apply,Algebra.TensorProduct.includeRight_apply,pair_tmul,map_one,one_mul]

theorem pair_comp (x : B →ₐ[K] R) (y : C →ₐ[K] R) (φ : R →ₐ[K] L) :
    φ.comp (pairEval x y) = pairEval (φ.comp x) (φ.comp y) := by
  apply Algebra.TensorProduct.ext
  · rw [AlgHom.comp_assoc,pair_left,pair_left]
  · change (φ.comp (pairEval x y)).comp Algebra.TensorProduct.includeRight =
      (pairEval (φ.comp x) (φ.comp y)).comp Algebra.TensorProduct.includeRight
    rw [AlgHom.comp_assoc,pair_right,pair_right]

theorem pair_unique (φ : B ⊗[K] C →ₐ[K] R) :
    pairEval (φ.comp Algebra.TensorProduct.includeLeft)
      (φ.comp Algebra.TensorProduct.includeRight) = φ := by
  apply Algebra.TensorProduct.ext
  · exact pair_left _ _
  · exact pair_right _ _

end BMSZ.Homogeneous
