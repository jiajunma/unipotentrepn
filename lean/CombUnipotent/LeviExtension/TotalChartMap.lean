import CombUnipotent.LeviExtension.TotalCoefficient
import CombUnipotent.Orbit.Eigenflag.PunctureRank
import Mathlib.RingTheory.Localization.BaseChange

/-! # The range inclusion undoes restriction of scalars -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open BMSZ.Orbit.Eigenflag

variable (P B F Ω N : Type) [CommRing P] [CommRing B] [Algebra ℂ P] [Algebra ℂ B]
    [Field F] [Field Ω] [Algebra F Ω] [AddCommGroup N] [Module B N]

/-- The range inclusion undoes restriction of scalars. -/
theorem total_chart_map (f : P →ₐ[ℂ] B) : letI : Algebra P f.range := f.rangeRestrict.toRingHom.toAlgebra; ∀ p : P, algebraMap f.range B (algebraMap P f.range p) = f p := by
  letI : Algebra P f.range := f.rangeRestrict.toRingHom.toAlgebra
  intro p
  rfl

end BMSZ.Theory.LeviExtension.Effective
