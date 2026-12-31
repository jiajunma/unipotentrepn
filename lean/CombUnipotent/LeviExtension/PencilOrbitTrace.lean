import CombUnipotent.LeviExtension.PencilOrbitImage
import CombUnipotent.Analysis.IntegralMarkOrbitSum

/-! # Intertwining identifies the two eigenvalue subspaces and their finranks -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Jordan ClassicalSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {U W Z : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] [FiniteDimensional ℂ Z]
    (A : End ℂ V) (B : End ℂ U) (R : End ℂ W) (S : End ℂ Z)

/-- Intertwining identifies the two eigenvalue subspaces and their finranks. -/
theorem pencil_orbit_trace (e : V ≃ₗ[ℂ] U) (he : ∀ v, B (e v) = e (A v)) : size A = size B := by
  have hfin (a : ℂ) :
      finrank ℂ (A.eigenspace a) = finrank ℂ (B.eigenspace a) := by
    calc
      finrank ℂ (A.eigenspace a) =
          finrank ℂ ((A.eigenspace a).map e.toLinearMap) :=
        (e.finrank_map_eq (A.eigenspace a)).symm
      _ = finrank ℂ (B.eigenspace a) := by
        rw [pencil_orbit_image (A := A) (B := B) e he a]
  unfold size
  exact Prod.ext (hfin 1) (hfin (-1))

end BMSZ.Theory.LeviExtension.Effective
