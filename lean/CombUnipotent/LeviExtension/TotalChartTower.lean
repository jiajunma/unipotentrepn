import CombUnipotent.LeviExtension.TotalCoefficient
import CombUnipotent.Orbit.Eigenflag.PunctureRank
import Mathlib.RingTheory.Localization.BaseChange

/-! # The three restricted scalar actions form a scalar tower -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open BMSZ.Orbit.Eigenflag

variable (P B F Ω N : Type) [CommRing P] [CommRing B] [Algebra ℂ P] [Algebra ℂ B]
    [Field F] [Field Ω] [Algebra F Ω] [AddCommGroup N] [Module B N]

/-- The three restricted scalar actions form a scalar tower. -/
theorem total_chart_tower (f : P →ₐ[ℂ] B) :
    letI : Algebra P f.range := f.rangeRestrict.toRingHom.toAlgebra;
    letI : Module f.range N := Module.compHom N (algebraMap f.range B);
    letI : Module P N := Module.compHom N f.toRingHom;
    IsScalarTower P f.range N := by
  letI : Algebra P f.range := f.rangeRestrict.toRingHom.toAlgebra
  letI : Module f.range N := Module.compHom N (algebraMap f.range B)
  letI : Module P N := Module.compHom N f.toRingHom
  constructor
  intro p a n
  change (f p * a.val) • n = f p • a.val • n
  exact mul_smul (f p) a.val n

end BMSZ.Theory.LeviExtension.Effective
