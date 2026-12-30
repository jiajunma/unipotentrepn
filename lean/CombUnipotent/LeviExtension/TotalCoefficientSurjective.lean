import CombUnipotent.LeviExtension.TotalCoefficient
import CombUnipotent.Orbit.Eigenflag.PunctureRank
import Mathlib.RingTheory.Localization.BaseChange

/-! # The range restriction is surjective -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open BMSZ.Orbit.Eigenflag

variable (P B F Ω N : Type) [CommRing P] [CommRing B] [Algebra ℂ P] [Algebra ℂ B]
    [Field F] [Field Ω] [Algebra F Ω] [AddCommGroup N] [Module B N]

/-- The range restriction is surjective. -/
theorem total_coefficient_surjective (f : P →ₐ[ℂ] B) :
    letI : Algebra P f.range := f.rangeRestrict.toRingHom.toAlgebra
    Function.Surjective (algebraMap P f.range) := by
  exact AlgHom.rangeRestrict_surjective f

end BMSZ.Theory.LeviExtension.Effective
