import CombUnipotent.LeviExtension.PencilBranchEmbedding
import CombUnipotent.LeviExtension.PencilBranchExtension
import CombUnipotent.LeviExtension.PencilBranchSwap
import CombUnipotent.LeviExtension.PencilBranchGrading
import CombUnipotent.LeviExtension.PencilBranchAction
import CombUnipotent.LeviExtension.PencilBranchEquation
import CombUnipotent.LeviExtension.PencilOrbitPair
import CombUnipotent.LeviExtension.PencilOrbitEmbedding
import CombUnipotent.LeviExtension.PencilOrbitProjection
import CombUnipotent.LeviExtension.PencilOrbitDiagonal
import CombUnipotent.LeviExtension.PencilOrbitConjugate
import CombUnipotent.LeviExtension.WittPunctured
import CombUnipotent.Analysis.IntegralMarkOrbitDiagram
import CombUnipotent.LeviExtension.PencilDoubleFormula

/-! # The required branch identity follows from extension and intertwining lemmas -/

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

/-- The required branch identity follows from extension and intertwining lemmas. -/
theorem pencil_branch_identity (u : ↥(middle Q E) ≃ₗ[ℂ] ↥(middle Q E)) (hu : u ∈ hE.adapted.space.complexK) (hxy : u.conj x = y) : ∃ l : V ≃ₗ[ℂ] V, (∀ v, Q.S (l v) = l (Q.S v)) ∧ (∀ v, (z • grading hE + middleLift hE y) (l v) = l ((z • grading hE + middleLift hE x) v)) := by
  obtain ⟨r, hr⟩ := pencil_orbit_pair (Q := Q) (E := E)
  obtain ⟨F, hF⟩ := pencil_orbit_embedding hE r
  obtain ⟨h0, hg⟩ := pencil_orbit_projection hE r hr F hF
  have hd := pencil_orbit_diagonal hE F h0
  obtain ⟨l, hl⟩ := pencil_branch_extension F u
  have hSu := (hE.adapted.space.mem_complexK.mp hu).2
  have hs := pencil_branch_swap hE F u l hl hd hSu
  have hgr := pencil_branch_grading hE F u l hl hg
  have hmiddle := pencil_branch_action hE F u l hl
    (fun q => pencil_branch_embedding (y := q) hE F r hF) hxy
  have hsum := pencil_branch_equation (z := z) hE l hgr hmiddle
  exact ⟨l, hs, hsum⟩

end BMSZ.Theory.LeviExtension.Effective
