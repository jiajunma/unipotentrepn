import CombUnipotent.LeviExtension.PencilDoubleFormula
import CombUnipotent.LeviExtension.PencilOrbitPair
import CombUnipotent.LeviExtension.PencilOrbitEmbedding
import CombUnipotent.LeviExtension.PencilOrbitProjection
import CombUnipotent.LeviExtension.PencilOrbitDiagonal
import CombUnipotent.LeviExtension.PencilOrbitConjugate
import CombUnipotent.LeviExtension.WittPunctured
import CombUnipotent.Analysis.IntegralMarkOrbitDiagram

/-! # Extend the middle-space equivalence along F -/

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

/-- Extend the middle-space equivalence along F. -/
theorem pencil_branch_extension : ∃ l : V ≃ₗ[ℂ] V, ∀ (a b : E) (w : middle Q E), l (F ((a, b), w)) = F ((a, b), u w) := by
  refine ⟨F.symm.trans (((LinearEquiv.refl ℂ (↥E × ↥E)).prodCongr u).trans F), ?_⟩
  intro a b w
  simp

end BMSZ.Theory.LeviExtension.Effective
