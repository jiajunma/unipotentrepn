import CombUnipotent.LeviExtension.WittMiddle

/-! # Compression to the middle Witt block -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open scoped TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)

/-- Compression to the middle Witt block. -/
def middleLiftCompression : End ℂ V →ₗ[ℂ] End ℂ (middle Q E) :=
  let p : V →ₗ[ℂ] middle Q E :=
    (LinearMap.fst ℂ (middle Q E) (opposite Q E)).comp
      ((LinearMap.snd ℂ E (middle Q E × opposite Q E)).comp hE.coordinates.symm.toLinearMap)
  (LinearMap.llcomp ℂ (middle Q E) V (middle Q E) p).comp
    ((LinearMap.llcomp ℂ (middle Q E) V V).flip (middle Q E).subtype)

end BMSZ.Theory.LeviExtension.CompactBase
