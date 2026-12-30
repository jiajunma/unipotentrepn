import CombUnipotent.LeviExtension.AmbientGraphCoefficients
import CombUnipotent.Orbit.Eigenflag.PunctureRank
import Mathlib.RingTheory.Localization.BaseChange
import CombUnipotent.LeviExtension.TotalCoefficient

/-! # Every tensor vanishes away from the support -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {P Ω N : Type} [CommRing P] [Field Ω] [Algebra P Ω]
    [AddCommGroup N] [Module P N]

/-- Every tensor vanishes away from the support. -/
theorem ambient_graph_support (p : P) (hp : ∀ n : N, p • n = 0) (hχ : algebraMap P Ω p ≠ 0) : Subsingleton (Ω ⊗[P] N) := by
  have H : ∀ z : Ω ⊗[P] N, z = 0 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul t n => exact ambient_graph_coefficients p hp hχ t n
    | add x y hx hy => rw [hx, hy, add_zero]
  exact Subsingleton.intro fun u v => (H u).trans (H v).symm

end BMSZ.Theory.LeviExtension.Effective
