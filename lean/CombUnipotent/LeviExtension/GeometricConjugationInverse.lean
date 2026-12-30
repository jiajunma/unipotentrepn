import CombUnipotent.LeviExtension.RegularOperator
import CombUnipotent.LeviExtension.RegularPointMap
import CombUnipotent.LeviExtension.CovariantTranslatePoint

/-! # Inverse conjugation of ambient matrices evaluated at a cover point -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective
open scoped TensorProduct

variable {V G Ω : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] {Q : ClassicalSpace V} (s : Cover G Q)
    [Field Ω] [Algebra ℂ Ω]

/-- Inverse conjugation of ambient matrices evaluated at a cover point. -/
def geometricConjugationInverse (χ : CoverRing.ring s →ₐ[ℂ] Ω) :
    End Ω (Ω ⊗[ℂ] End ℂ V) :=
  regularOperator (regularPointMap χ (End ℂ V))
    (fun g : G ↦ (s.rep g⁻¹).conj.toLinearMap)

end BMSZ.Theory.LeviExtension.CompactBase
