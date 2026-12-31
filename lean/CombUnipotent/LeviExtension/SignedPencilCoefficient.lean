import CombUnipotent.LeviExtension.SignedPencilZero
import CombUnipotent.LeviExtension.SignedPencilTime
import CombUnipotent.Orbit.Eigenflag.CayleyConjugation
import CombUnipotent.Orbit.Eigenflag.CayleyVariation
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.RegularFrameValues

/-! # The squared time coordinate gives a zero first-order reading on a regular vector -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V α : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [Finite α] (e : E ≃ₗ[ℂ] (Option α → ℂ))
    (a : Option α → TrivSqZeroExt ℂ ℂ) (T A : V) (H : E → V)

/-- The squared time coordinate gives a zero first-order reading on a regular vector. -/
theorem signed_pencil_coefficient (hx : local_point a) (ha : ∀ i, (a i).fst = 0) (hH : regular_vector e H) :
    variation e a (fun y ↦ (e y none)^2 • H y) 0 := by
  classical
  unfold variation
  intro l
  have ht : rational_value e a (fun y ↦ e y none) (a none) := by
    have h := rational_value.polynomial e a (MvPolynomial.X none)
    simpa only [MvPolynomial.aeval_X] using h
  have hzz : a none * a none = 0 := signed_pencil_zero a (ha none)
  have hts : rational_value e a (fun y ↦ (e y none) ^ 2) 0 := by
    simpa only [pow_two, hzz] using (rational_value.mul ht ht)
  obtain ⟨b, hb⟩ := (hH l).evaluate hx
  have hr : rational_value e a (fun y ↦ l ((e y none) ^ 2 • H y)) 0 := by
    simpa only [zero_mul, map_smul, smul_eq_mul] using
      (rational_value.mul hts hb)
  have hv :
      (l ((fun y ↦ (e y none) ^ 2 • H y) 0), l (0 : V)) =
        (0 : TrivSqZeroExt ℂ ℂ) := by
    apply TrivSqZeroExt.ext
    · simp
    · simp
  rw [hv]
  exact hr

end BMSZ.Theory.LeviExtension.Effective
