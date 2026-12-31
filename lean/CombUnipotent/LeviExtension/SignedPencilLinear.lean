import CombUnipotent.LeviExtension.SignedPencilTime
import CombUnipotent.Orbit.Eigenflag.CayleyConjugation
import CombUnipotent.Orbit.Eigenflag.CayleyVariation
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.RegularFrameValues

/-! # Multiplying the time and constant readings proves the linear pencil variation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V α : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [Finite α] (e : E ≃ₗ[ℂ] (Option α → ℂ))
    (a : Option α → TrivSqZeroExt ℂ ℂ) (T A : V) (H : E → V)

/-- Multiplying the time and constant readings proves the linear pencil variation. -/
theorem signed_pencil_linear (ha : ∀ i, (a i).fst = 0) :
    variation e a (fun y ↦ (e y none) • A) ((a none).snd • A) := by
  intro l
  have ht : rational_value e a (fun y ↦ e y none) (a none) := by
    simpa only [MvPolynomial.aeval_X] using
      rational_value.polynomial e a (MvPolynomial.X none)
  have hc := rational_value.constant e a (l A)
  have hprod := ht.mul hc
  have hval :
      a none * algebraMap ℂ (TrivSqZeroExt ℂ ℂ) (l A) =
        ((l ((e 0 none) • A), l ((a none).snd • A)) :
          TrivSqZeroExt ℂ ℂ) := by
    apply TrivSqZeroExt.ext <;>
      simp [ha none, map_smul, smul_eq_mul, mul_comm]
    left
    rfl
  rw [hval] at hprod
  apply hprod.congr
  apply near_zero.all
  intro y
  simp [map_smul, smul_eq_mul]

end BMSZ.Theory.LeviExtension.Effective
