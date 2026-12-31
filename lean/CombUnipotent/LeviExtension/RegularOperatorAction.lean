import CombUnipotent.LeviExtension.RegularPointApply
import CombUnipotent.LeviExtension.RegularPointScalar
import CombUnipotent.LeviExtension.RegularOperatorApply
import CombUnipotent.LeviExtension.RegularCompose

/-! # The specialized linear operator acts on the specialized value of each regular vector family -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- The specialized linear operator acts on the specialized value of each regular vector family. -/
theorem regular_operator_action (χ : A →ₐ[ℂ] Ω) (T : G → U →ₗ[ℂ] W)
    (hT : ∀ u, (fun g ↦ T g u) ∈ regular A W)
    {y : G → U} (hy : y ∈ regular A U) :
    regularPointMap χ W (fun g ↦ T g (y g)) =
      regularOperator (regularPointMap χ W) T (regularPointMap χ U y) := by
  refine Submodule.span_induction
    (motive := fun z _ ↦
      regularPointMap χ W (fun g ↦ T g (z g)) =
        regularOperator (regularPointMap χ W) T (regularPointMap χ U z))
    ?_ ?_ ?_ ?_ hy
  · intro z hz
    obtain ⟨u, rfl⟩ := hz
    change regularPointMap χ W (fun g ↦ T g u) =
      regularOperator (regularPointMap χ W) T (regularPointMap χ U (fun _ ↦ u))
    rw [regular_point_apply χ u, regular_operator_apply, one_smul]
  · have hzero : (fun g ↦ T g ((0 : G → U) g)) = (0 : G → W) := by
      funext g
      exact map_zero (T g)
    rw [hzero]
    simp only [map_zero]
  · intro x z _ _ px pz
    have hadd : (fun g ↦ T g ((x + z) g)) =
        (fun g ↦ T g (x g)) + (fun g ↦ T g (z g)) := by
      funext g
      simp only [Pi.add_apply, map_add]
    rw [hadd]
    simp only [map_add, px, pz]
  · intro a z hz pz
    have hsmul : (fun g ↦ T g ((a • z) g)) =
        a • (fun g ↦ T g (z g)) := by
      funext g
      change T g (a.1 g • z g) = a.1 g • T g (z g)
      exact map_smul (T g) (a.1 g) (z g)
    rw [hsmul,
      regular_point_scalar χ a (regular_compose T hT hz),
      regular_point_scalar χ a hz, map_smul, pz]

end BMSZ.Theory.LeviExtension.CompactBase
