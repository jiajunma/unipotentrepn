import CombUnipotent.LeviExtension.TotalCoefficient
import CombUnipotent.Orbit.Eigenflag.PunctureRank
import Mathlib.RingTheory.Localization.BaseChange

/-! # The restricted range action forms a scalar tower with B and N -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open BMSZ.Orbit.Eigenflag

variable (P B F Ω N : Type) [CommRing P] [CommRing B] [Algebra ℂ P] [Algebra ℂ B]
    [Field F] [Field Ω] [Algebra F Ω] [AddCommGroup N] [Module B N]

/-- The restricted range action forms a scalar tower with B and N. -/
theorem total_localization_scalar (f : P →ₐ[ℂ] B) :
    letI : Module f.range N := Module.compHom N (algebraMap f.range B)
    IsScalarTower f.range B N := by
  letI : Module f.range N := Module.compHom N (algebraMap f.range B)
  constructor
  intro a b n
  change (algebraMap f.range B a * b) • n = algebraMap f.range B a • (b • n)
  exact mul_smul (algebraMap f.range B a) b n

end BMSZ.Theory.LeviExtension.Effective
