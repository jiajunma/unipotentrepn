import CombUnipotent.LeviExtension.TotalChartMap
import CombUnipotent.Orbit.Eigenflag.PunctureRank
import Mathlib.RingTheory.Localization.BaseChange
import CombUnipotent.LeviExtension.TotalCoefficient

/-! # The range inclusion identifies the restricted algebra map with f -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open BMSZ.Orbit.Eigenflag

variable (P B F Ω N : Type) [CommRing P] [CommRing B] [Algebra ℂ P] [Algebra ℂ B]
    [Field F] [Field Ω] [Algebra F Ω] [AddCommGroup N] [Module B N]

/-- The range inclusion identifies the restricted algebra map with f. -/
theorem total_chart_comparison (f : P →ₐ[ℂ] B) (ψ : B →+* F) (α : P →+* Ω)
    (hα : ∀ p : P, algebraMap F Ω (ψ (f p)) = α p) :
    letI : Algebra P f.range := f.rangeRestrict.toRingHom.toAlgebra
    ∀ p : P, algebraMap F Ω (ψ (algebraMap f.range B (algebraMap P f.range p))) = α p := by
  letI : Algebra P f.range := f.rangeRestrict.toRingHom.toAlgebra
  intro p
  rw [total_chart_map P B f p]
  exact hα p

end BMSZ.Theory.LeviExtension.Effective
