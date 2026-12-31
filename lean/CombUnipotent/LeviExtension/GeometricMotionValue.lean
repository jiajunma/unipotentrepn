import CombUnipotent.LeviExtension.GeometricMotionComposition
import CombUnipotent.LeviExtension.RegularOperatorApply
import CombUnipotent.LeviExtension.RegularPointMap
import CombUnipotent.LeviExtension.RegularPointTensor

/-! # Composition of the tensor-induced maps -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {G U W B : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [CommRing B] [Algebra ℂ B] {A : Subalgebra ℂ (G → ℂ)}
    (i : A →ₐ[ℂ] B) (T : G → U →ₗ[ℂ] W)
    {Ω : Type} [Field Ω] [Algebra ℂ Ω] (w : B →ₐ[ℂ] Ω)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Composition of the tensor-induced maps. -/
theorem geometric_motion_value {G : Type} {W : Type} [AddCommGroup W] [Module ℂ W]
    {B : Type} [CommRing B] [Algebra ℂ B] {A : Subalgebra ℂ (G → ℂ)}
    (i : A →ₐ[ℂ] B) {Ω : Type} [Field Ω] [Algebra ℂ Ω]
    (w : B →ₐ[ℂ] Ω) (F : G → W) :
    w.toLinearMap.rTensor W (i.toLinearMap.rTensor W ((tensorFunctions A W).leftInverse F)) =
      regularPointMap (w.comp i) W F := by
  simpa [regularPointMap] using
    (geometric_motion_composition i w ((tensorFunctions A W).leftInverse F))

end BMSZ.Theory.LeviExtension.CompactBase
