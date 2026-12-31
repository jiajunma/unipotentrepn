import CombUnipotent.LeviExtension.PencilDoubleFormula
import CombUnipotent.LeviExtension.PencilOrbitPair
import CombUnipotent.LeviExtension.PencilOrbitEmbedding
import CombUnipotent.LeviExtension.PencilOrbitProjection
import CombUnipotent.LeviExtension.PencilOrbitDiagonal
import CombUnipotent.LeviExtension.PencilOrbitConjugate
import CombUnipotent.LeviExtension.WittPunctured
import CombUnipotent.Analysis.IntegralMarkOrbitDiagram

/-! # The pencil branch action commutes with the specified middle lifts -/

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

/-- The pencil branch action commutes with the specified middle lifts. -/
theorem pencil_branch_action
    (hl : ∀ (a b : E) (w : middle Q E), l (F ((a, b), w)) = F ((a, b), u w))
    (hm : ∀ (q : End ℂ (middle Q E)) (a b : E) (w : middle Q E), middleLift hE q (F ((a, b), w)) = F ((0, 0), q w))
    (hxy : u.conj x = y) :
    ∀ v, middleLift hE y (l v) = l (middleLift hE x v) := by
  intro v
  obtain ⟨⟨⟨a, b⟩, w⟩, rfl⟩ := F.surjective v
  rw [hl a b w, hm y a b (u w), hm x a b w, hl 0 0 (x w), ← hxy]
  change F ((0, 0), u (x (u.symm (u w)))) = F ((0, 0), u (x w))
  rw [LinearEquiv.symm_apply_apply]

end BMSZ.Theory.LeviExtension.Effective
