import CombUnipotent.LeviExtension.PencilDoubleFormula
import CombUnipotent.LeviExtension.PencilOrbitPair
import CombUnipotent.LeviExtension.PencilOrbitEmbedding
import CombUnipotent.LeviExtension.PencilOrbitProjection
import CombUnipotent.LeviExtension.PencilOrbitDiagonal
import CombUnipotent.LeviExtension.PencilOrbitConjugate
import CombUnipotent.LeviExtension.WittPunctured
import CombUnipotent.Analysis.IntegralMarkOrbitDiagram

/-! # Linearity intertwines the two pencil branch operators with l -/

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

/-- Linearity intertwines the two pencil branch operators with l. -/
theorem pencil_branch_equation (hg : ∀ v, grading hE (l v) = l (grading hE v)) (hm : ∀ v, middleLift hE y (l v) = l (middleLift hE x v)) : ∀ v, (z • grading hE + middleLift hE y) (l v) = l ((z • grading hE + middleLift hE x) v) := by
  intro v
  simp only [LinearMap.add_apply, LinearMap.smul_apply]
  rw [hg v, hm v, map_add, map_smul]

end BMSZ.Theory.LeviExtension.Effective
