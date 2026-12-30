import CombUnipotent.LeviExtension.RegularPointMap
import CombUnipotent.LeviExtension.RegularOperator
import CombUnipotent.LeviExtension.CovariantTranslate

/-! # Specialization of the change of frame -/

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

/-- The scalar extension of the translated family evaluated at a
character of the full cover ring. The sign of translation is fixed
by the convention in `covariantTranslate`. -/
def covariantTranslatePoint (hs : ClassicalCover s) (hl : H ≤ levi s E)
    (D : H → End ℂ U) (χ : CoverRing.ring s →ₐ[ℂ] Ω) :
    End Ω (Ω ⊗[ℂ] (covariantModule hE hl D)) :=
  let F := covariantModule hE hl D
  letI : AddCommGroup ↥F := F.addCommGroup
  letI : Module ℂ ↥F := F.module'
  regularOperator (U := ↥F) (W := ↥F) (Ω := Ω) (G := G) (regularPointMap χ ↥F)
    (covariantTranslate hE hs hl D)

end BMSZ.Theory.LeviExtension.CompactBase
