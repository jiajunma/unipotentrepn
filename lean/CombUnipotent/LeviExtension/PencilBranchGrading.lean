import CombUnipotent.LeviExtension.PencilDoubleFormula
import CombUnipotent.LeviExtension.PencilOrbitPair
import CombUnipotent.LeviExtension.PencilOrbitEmbedding
import CombUnipotent.LeviExtension.PencilOrbitProjection
import CombUnipotent.LeviExtension.PencilOrbitDiagonal
import CombUnipotent.LeviExtension.PencilOrbitConjugate
import CombUnipotent.LeviExtension.WittPunctured
import CombUnipotent.Analysis.IntegralMarkOrbitDiagram

/-! # Grading commutes with l on every pencil branch -/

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

/-- Grading commutes with l on every pencil branch. -/
theorem pencil_branch_grading (hl : ∀ (a b : E) (w : middle Q E), l (F ((a, b), w)) = F ((a, b), u w))
    (hg : ∀ (a b : E) (w : middle Q E), grading hE (F ((a, b), w)) = F ((a, -b), 0)) :
    ∀ v, grading hE (l v) = l (grading hE v) := by
  intro v
  obtain ⟨⟨⟨a, b⟩, w⟩, rfl⟩ := F.surjective v
  rw [hl a b w, hg a b (u w), hg a b w, hl a (-b) 0, map_zero]

end BMSZ.Theory.LeviExtension.Effective
