import CombUnipotent.Orbit.Eigenflag.CayleyConjugation
import CombUnipotent.Orbit.Eigenflag.CayleyVariation
import CombUnipotent.Orbit.Eigenflag.RegularExpansion

/-! # Conjugation by the value of motion at zero is the identity on N 0 -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V σ : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup E] [Module ℂ E] [Finite σ]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (d : E →ₗ[ℂ] End ℂ V) (N : E → End ℂ V)
    (a : σ → TrivSqZeroExt ℂ ℂ) (A : End ℂ V)

/-- Conjugation by the value of motion at zero is the identity on N 0. -/
theorem cayley_path_centre (d : E →ₗ[ℂ] End ℂ V) (N : E → End ℂ V) :
    conjugated (motion d (0 : E)) (N (0 : E)) - N (0 : E) = (0 : End ℂ V) := by
  rw [motion_zero d]
  simp only [conjugated, Ring.inverse_one, one_mul, mul_one, sub_self]

end BMSZ.Theory.LeviExtension.Effective
