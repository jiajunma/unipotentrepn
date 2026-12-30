import CombUnipotent.LeviExtension.EntryTensorEquivalence
import CombUnipotent.Orbit.Eigenflag.PunctureRank
import Mathlib.RingTheory.Localization.BaseChange
import CombUnipotent.LeviExtension.TotalCoefficient

/-! # Annihilator action forces the pure tensor to vanish -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {P Ω N : Type} [CommRing P] [Field Ω] [Algebra P Ω]
    [AddCommGroup N] [Module P N]

/-- Annihilator action forces the pure tensor to vanish. -/
theorem ambient_graph_coefficients (p : P) (hp : ∀ n : N, p • n = 0)
    (hχ : algebraMap P Ω p ≠ 0) (z : Ω) (n : N) :
    z ⊗ₜ[P] n = 0 := by
  have hz : p • ((algebraMap P Ω p)⁻¹ * z) = z := by
    rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ hχ, one_mul]
  rw [← hz, TensorProduct.smul_tmul, hp n, TensorProduct.tmul_zero]

end BMSZ.Theory.LeviExtension.Effective
