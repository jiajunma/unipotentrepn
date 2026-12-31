import CombUnipotent.LeviExtension.PencilBranchIdentity
import CombUnipotent.LeviExtension.PencilBranchOrbit
import CombUnipotent.LeviExtension.PencilBranchAmbient
import CombUnipotent.LeviExtension.PencilOrbitPair
import CombUnipotent.LeviExtension.PencilOrbitEmbedding
import CombUnipotent.LeviExtension.PencilOrbitProjection
import CombUnipotent.LeviExtension.PencilOrbitDiagonal
import CombUnipotent.LeviExtension.PencilOrbitConjugate
import CombUnipotent.LeviExtension.WittPunctured
import CombUnipotent.Analysis.IntegralMarkOrbitDiagram
import CombUnipotent.LeviExtension.PencilDoubleFormula

/-! # A compatible branch identity gives conjugation by complexK -/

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

/-- A compatible branch identity gives conjugation by complexK. -/
theorem pencil_branch_conjugate (hx : x ∈ hE.adapted.space.p) (hnx : IsNilpotent x) (hfx : Fits hE.adapted.space x (MYD.positive Y)) (hy : y ∈ hE.adapted.space.p) (hny : IsNilpotent y) (hfy : Fits hE.adapted.space y (MYD.positive Y)) : ∃ i ∈ Q.complexK, i.conj (z • grading hE + middleLift hE x) = z • grading hE + middleLift hE y := by
  obtain ⟨u, hu, hxy⟩ := pencil_branch_orbit hE hx hnx hfx hy hny hfy
  obtain ⟨l, hs, hl⟩ := pencil_branch_identity (z := z) hE u hu hxy
  have hx' := pencil_branch_ambient (z := z) hE hx
  have hy' := pencil_branch_ambient (z := z) hE hy
  exact pencil_orbit_conjugate l hx' hy' hl hs

end BMSZ.Theory.LeviExtension.Effective
