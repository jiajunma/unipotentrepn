import CombUnipotent.LeviExtension.PencilOrbitLeft
import CombUnipotent.Analysis.IntegralMarkOrbitSum

/-! # Construct the intertwining equivalence by comparing involution sizes -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Jordan ClassicalSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {U W Z : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] [FiniteDimensional ℂ Z]
    (D : End ℂ V) (R : End ℂ W) (S : End ℂ Z)

/-- Construct the intertwining equivalence by comparing involution sizes. -/
theorem pencil_orbit_right (hD : ∀ v, D (D v) = v) (he : finrank ℂ V = finrank ℂ U) :
    ∃ e : (V × V) ≃ₗ[ℂ] (U × U), ∀ v,
      (LinearEquiv.prodComm ℂ U U).toLinearMap (e v) =
        e (((LinearEquiv.prodComm ℂ V V).toLinearMap.comp (D.prodMap D)) v) := by
  obtain ⟨g, e, heq⟩ := pencil_orbit_left D hD he
  refine ⟨e, ?_⟩
  rintro ⟨a, b⟩
  change ((e (a, b)).2, (e (a, b)).1) = e (D b, D a)
  rw [heq a b, heq (D b) (D a)]
  simp [hD]

end BMSZ.Theory.LeviExtension.Effective
