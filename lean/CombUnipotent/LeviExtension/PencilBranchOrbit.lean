import CombUnipotent.LeviExtension.PencilDoubleFormula
import CombUnipotent.LeviExtension.PencilOrbitPair
import CombUnipotent.LeviExtension.PencilOrbitEmbedding
import CombUnipotent.LeviExtension.PencilOrbitProjection
import CombUnipotent.LeviExtension.PencilOrbitDiagonal
import CombUnipotent.LeviExtension.PencilOrbitConjugate
import CombUnipotent.LeviExtension.WittPunctured
import CombUnipotent.Analysis.IntegralMarkOrbitDiagram

/-! # The orbit equality follows from the diagonal case of Graded.orbit_iff -/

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

/-- The orbit equality follows from the diagonal case of Graded.orbit_iff. -/
theorem pencil_branch_orbit
    (hx : x ∈ hE.adapted.space.p) (hnx : IsNilpotent x)
    (hfx : Fits hE.adapted.space x (MYD.positive Y))
    (hy : y ∈ hE.adapted.space.p) (hny : IsNilpotent y)
    (hfy : Fits hE.adapted.space y (MYD.positive Y)) :
    ∃ u ∈ hE.adapted.space.complexK, u.conj x = y := by
  exact (Graded.orbit_iff hx hy hnx hny hfx hfy).mp rfl

end BMSZ.Theory.LeviExtension.Effective
