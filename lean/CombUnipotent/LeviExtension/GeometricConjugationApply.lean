import CombUnipotent.LeviExtension.RegularInverseOperators
import CombUnipotent.LeviExtension.StableCoefficientOrbit

/-! # Conjugation by g cancels conjugation by g⁻¹ -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Regular
open scoped TensorProduct

variable {V G Ω : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] {Q : ClassicalSpace V} (s : Cover G Q)
    [Field Ω] [Algebra ℂ Ω]

/-- Conjugation by g cancels conjugation by g⁻¹. -/
theorem geometric_conjugation_apply (g : G) (y : End ℂ V) :
    (s.rep g).conj.toLinearMap ((s.rep g⁻¹).conj.toLinearMap y) = y := by
  apply LinearMap.ext
  intro v
  have hg : s.rep g⁻¹ = (s.rep g).symm := by
    exact map_inv s.rep g
  rw [hg]
  change (s.rep g) ((s.rep g).symm (y ((s.rep g) ((s.rep g).symm v)))) = y v
  simp

end BMSZ.Theory.LeviExtension.CompactBase
