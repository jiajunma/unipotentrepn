import CombUnipotent.LeviExtension.PencilBranchConjugate
import CombUnipotent.LeviExtension.PencilBranchLift
import CombUnipotent.LeviExtension.PencilOrbitPair
import CombUnipotent.LeviExtension.PencilOrbitEmbedding
import CombUnipotent.LeviExtension.PencilOrbitProjection
import CombUnipotent.LeviExtension.PencilOrbitDiagonal
import CombUnipotent.LeviExtension.PencilOrbitConjugate
import CombUnipotent.LeviExtension.WittPunctured
import CombUnipotent.Analysis.IntegralMarkOrbitDiagram
import CombUnipotent.LeviExtension.PencilDoubleFormula

/-! # The pencil branch at y transfers to the pencil branch at x -/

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
    {Y : SYD}

/-- The pencil branch at y transfers to the pencil branch at x. -/
theorem pencil_branch_fixed (hx : x ∈ hE.adapted.space.p) (hnx : IsNilpotent x) (hfx : Fits hE.adapted.space x (MYD.positive Y)) (hy : y ∈ hE.adapted.space.p) (hny : IsNilpotent y) (hfy : Fits hE.adapted.space y (MYD.positive Y)) (hf : ∀ z : ℂ, z ≠ 0 → ∃ g : G, T + z • L + z^2 • Z = total hE s g z y) :
    ∀ z : ℂ, z ≠ 0 → ∃ g : G, T + z • L + z^2 • Z = total hE s g z x := by
  intro z hz
  obtain ⟨g, hg⟩ := hf z hz
  have hi := pencil_branch_conjugate (z := z) hE hx hnx hfx hy hny hfy
  obtain ⟨k, hk⟩ := pencil_branch_lift hE s g hi
  exact ⟨k, hg.trans hk⟩

end BMSZ.Theory.LeviExtension.Effective
