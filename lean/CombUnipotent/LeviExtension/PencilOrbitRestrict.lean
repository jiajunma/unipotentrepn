import CombUnipotent.LeviExtension.PencilOrbitRange
import CombUnipotent.LeviExtension.WittGrading
import CombUnipotent.LeviExtension.WittMiddle

/-! # Restrict Y to the middle and verify both p-membership conditions -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    (Y : End ℂ V)

/-- Restrict Y to the middle and verify both p-membership conditions. -/
theorem pencil_orbit_restrict (hE : Isotropic Q E) (Y : End ℂ V) (hy : Y ∈ Q.p) (h : grading hE * Y = 0) : ∃ y : End ℂ (middle Q E), y ∈ hE.adapted.space.p ∧ ∀ w : middle Q E, (y w : V) = Y w := by
  have r : ∀ v : V, Y v ∈ middle Q E := pencil_orbit_range hE Y h
  let y : End ℂ (middle Q E) :=
    { toFun := fun w => ⟨Y (w : V), r (w : V)⟩
      map_add' := by
        intro w₁ w₂
        apply Subtype.ext
        simp
      map_smul' := by
        intro c w
        apply Subtype.ext
        simp }
  have hv : ∀ w : middle Q E, (y w : V) = Y w := by
    intro w
    rfl
  refine ⟨y, ?_, hv⟩
  constructor
  · intro x z
    exact hy.1 (x : V) (z : V)
  · intro w
    apply Subtype.ext
    exact hy.2 (w : V)

end BMSZ.Theory.LeviExtension.Effective
