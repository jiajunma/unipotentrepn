import CombUnipotent.LeviExtension.LeftTranslateRegular
import CombUnipotent.LeviExtension.CovariantModule

/-! # Left translation preserves the covariant module for arbitrary right operators -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}

/-- Left translation preserves the covariant module for arbitrary right operators. -/
theorem covariant_translate_mem (hs : ClassicalCover s) (hl : H ≤ levi s E)
    (D : H → End ℂ U) {x : G → U} (hx : x ∈ covariantModule hE hl D) (g : G) :
    (fun k ↦ x (g * k)) ∈ covariantModule hE hl D := by
  refine ⟨left_translate_regular hs g hx.1, ?_⟩
  intro k h
  change x (g * (k * h.val)) = D h (x (g * k))
  rw [← mul_assoc, hx.2 (g * k) h]

end BMSZ.Theory.LeviExtension.CompactBase
