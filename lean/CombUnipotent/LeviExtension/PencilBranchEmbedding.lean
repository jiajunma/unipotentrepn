import CombUnipotent.LeviExtension.PencilDoubleFormula
import CombUnipotent.LeviExtension.PencilOrbitPair
import CombUnipotent.LeviExtension.PencilOrbitEmbedding
import CombUnipotent.LeviExtension.PencilOrbitProjection
import CombUnipotent.LeviExtension.PencilOrbitDiagonal
import CombUnipotent.LeviExtension.PencilOrbitConjugate
import CombUnipotent.LeviExtension.WittPunctured
import CombUnipotent.Analysis.IntegralMarkOrbitDiagram

/-! # The branch formula follows by coordinate rewriting -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {T L Z : End ℂ V} {E : Submodule ℂ V}
    (hE : Isotropic Q E) {G : Type} [Group G] (s : Cover G Q)
    {x y : End ℂ (middle Q E)} {z : ℂ}
    (F : ((↥E × ↥E) × ↥(middle Q E)) ≃ₗ[ℂ] V)
    (u : ↥(middle Q E) ≃ₗ[ℂ] ↥(middle Q E)) (l : V ≃ₗ[ℂ] V)

/-- The branch formula follows by coordinate rewriting. -/
theorem pencil_branch_embedding
    (r : ↥E ≃ₗ[ℂ] ↥(opposite Q E))
    (hF : ∀ (a b : E) (w : middle Q E), F ((a, b), w) = hE.coordinates (a, w, r b)) :
    ∀ (a b : E) (w : middle Q E),
      middleLift hE y (F ((a, b), w)) = F ((0, 0), y w) := by
  intro a b w
  calc
    middleLift hE y (F ((a, b), w)) =
        middleLift hE y (hE.coordinates (a, w, r b)) := by
      rw [hF a b w]
    _ = hE.coordinates (0, y w, 0) :=
      middle_blocks hE y (a, w, r b)
    _ = hE.coordinates (0, y w, r 0) := by
      rw [map_zero r]
    _ = F ((0, 0), y w) := (hF 0 0 (y w)).symm

end BMSZ.Theory.LeviExtension.Effective
