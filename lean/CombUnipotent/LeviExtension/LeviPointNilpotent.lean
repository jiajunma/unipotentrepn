import CombUnipotent.LeviExtension.RegularEndNilpotent
import CombUnipotent.LeviExtension.LeviPointPower
import CombUnipotent.LeviExtension.RegularOperatorApply
import CombUnipotent.LeviExtension.GeometricConjugationMultiply
import CombUnipotent.LeviExtension.RegularPointApply
import CombUnipotent.LeviExtension.RegularPointPost
import CombUnipotent.LeviExtension.RegularPointScalar
import CombUnipotent.LeviExtension.RegularPost

/-! # A regular conjugate family remains nilpotent after point evaluation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G W Ω : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}


/-- A regular conjugate family remains nilpotent after point evaluation. -/
theorem levi_point_nilpotent (χ : A →ₐ[ℂ] Ω) (r : G → (W ≃ₗ[ℂ] W)) (e : End ℂ W) (he : IsNilpotent e) (hr : (fun g : G ↦ (r g).conj.toLinearMap e) ∈ regular A (End ℂ W)) : IsNilpotent (regularOperator (regularPointMap χ (End ℂ W)) (fun g : G ↦ (r g).conj.toLinearMap) ((1 : Ω) ⊗ₜ[ℂ] e)) := by
  obtain ⟨n, hn⟩ := he
  have hf : IsNilpotent (fun g : G ↦ (r g).conj.toLinearMap e) := by
    refine ⟨n, ?_⟩
    rw [levi_point_power]
    funext g
    simp [hn]
  rw [regular_operator_apply, one_smul]
  exact regular_end_nilpotent χ hr hf

end BMSZ.Theory.LeviExtension.CompactBase
