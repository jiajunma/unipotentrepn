import CombUnipotent.LeviExtension.RegularPointMap
import CombUnipotent.LeviExtension.CovariantModule

/-! # Evaluation of regular sections at a geometric point of the cover -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open scoped TensorProduct
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- Evaluate a complex covariant at a character of the cover ring,
then extend the resulting map by scalars. -/
def geometricPointEvaluation (hl : H ≤ levi s E) (D : H → End ℂ U)
    (χ : CoverRing.ring s →ₐ[ℂ] Ω) :
    Ω ⊗[ℂ] (covariantModule hE hl D) →ₗ[Ω] Ω ⊗[ℂ] U :=
  ((regularPointMap χ U).comp
    ((covariantModule hE hl D).subtype.restrictScalars ℂ)).liftBaseChange Ω

end BMSZ.Theory.LeviExtension.CompactBase
