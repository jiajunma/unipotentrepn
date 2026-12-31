import CombUnipotent.LeviExtension.PencilDoubleFormula
import CombUnipotent.LeviExtension.PencilOrbitPair
import CombUnipotent.LeviExtension.PencilOrbitEmbedding
import CombUnipotent.LeviExtension.PencilOrbitProjection
import CombUnipotent.LeviExtension.PencilOrbitDiagonal
import CombUnipotent.LeviExtension.PencilOrbitConjugate
import CombUnipotent.LeviExtension.WittPunctured
import CombUnipotent.Analysis.IntegralMarkOrbitDiagram

/-! # The pencil branch intertwines Q.S and l -/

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

/-- The pencil branch intertwines Q.S and l. -/
theorem pencil_branch_swap (hl : ∀ (a b : E) (w : middle Q E), l (F ((a,b),w)) = F ((a,b),u w)) (hd : ∀ (a b : E) (w : middle Q E), Q.S (F ((a,b),w)) = F ((b,a),hE.adapted.space.S w)) (hu : ∀ w, hE.adapted.space.S (u w) = u (hE.adapted.space.S w)) : ∀ v, Q.S (l v) = l (Q.S v) := by
  intro v
  obtain ⟨⟨⟨a, b⟩, w⟩, rfl⟩ := F.surjective v
  rw [hl a b w, hd a b (u w), hd a b w,
    hl b a (hE.adapted.space.S w), hu w]

end BMSZ.Theory.LeviExtension.Effective
