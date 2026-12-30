import CombUnipotent.LeviExtension.GeometricConjugationMultiply
import CombUnipotent.LeviExtension.RegularPointPost
import CombUnipotent.LeviExtension.RegularPointApply
import CombUnipotent.LeviExtension.RegularPost
import CombUnipotent.LeviExtension.RegularPointScalar
import CombUnipotent.LeviExtension.RegularOperatorApply

/-! # Left multiplication by a constant preserves regularity and is detected by point evaluation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G W Ω : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}


/-- Left multiplication by a constant preserves regularity and is detected by point evaluation. -/
theorem middle_point_multiply (χ : A →ₐ[ℂ] Ω) (x : End ℂ W) {v : G → End ℂ W}
    (hv : v ∈ regular A (End ℂ W)) :
    let P := regularPointMap χ (End ℂ W);
    Function.const G x * v ∈ regular A (End ℂ W) ∧
      P (Function.const G x * v) = P (Function.const G x) * P v := by
  dsimp only
  have hfun : (fun g ↦ (Algebra.lmul ℂ (End ℂ W) x) (v g)) =
      Function.const G x * v := by
    rfl
  have hreg := regular_post hv (Algebra.lmul ℂ (End ℂ W) x)
  rw [hfun] at hreg
  refine ⟨hreg, ?_⟩
  have hpost := regular_point_post χ (Algebra.lmul ℂ (End ℂ W) x) hv
  rw [hfun] at hpost
  have hx : regularPointMap χ (End ℂ W) (Function.const G x) =
      (1 : Ω) ⊗ₜ[ℂ] x := by
    exact regular_point_apply χ x
  calc
    regularPointMap χ (End ℂ W) (Function.const G x * v) =
        (Algebra.lmul ℂ (End ℂ W) x).baseChange Ω
          (regularPointMap χ (End ℂ W) v) := hpost
    _ = ((1 : Ω) ⊗ₜ[ℂ] x) * regularPointMap χ (End ℂ W) v :=
      geometric_conjugation_multiply x (regularPointMap χ (End ℂ W) v)
    _ = regularPointMap χ (End ℂ W) (Function.const G x) *
        regularPointMap χ (End ℂ W) v := by
      rw [hx]

end BMSZ.Theory.LeviExtension.CompactBase
