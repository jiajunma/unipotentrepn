import CombUnipotent.Theory.FlagTopologySplit
import CombUnipotent.Theory.FlagTopologyAxis

/-! # The split torus is closed in the given special orthogonal group -/

noncomputable section

namespace BMSZ.Theory.FlagTopology
open GoodUnitary (Slots)
open FineMatrix (Frame Model)
open FineRefine (minimal inclusion factors)
open SplitVogan (Torus Character)
open ClassicalSpace (Coord)
open Analysis.SectionTen.InductionStep
open FineMatrix.Native (full restricted character)
open Topology
open scoped Classical Matrix

open OrthogonalCartan (Basis refined witt)
open PrincipalFlag.Ordinary (cartan)
namespace Ordinary
variable {S : ClassicalGroup} {n r : ℕ} {b : DualPart} {F : Frame S.space n}
    (d : S.CoverData) (hl : S.sig.kind ≠ .M) (B : Basis F r) (e : Fin n ≃ Slots b)

theorem continuous : Continuous (refined d hl B e) := by
  apply continuous_induced_rng.mpr
  apply continuous_induced_rng.mpr
  apply (faithful_cover d hl).isEmbedding.continuous_iff.mpr
  apply continuous_of_written B.u
  intro x
  obtain ⟨v,rfl⟩ := (witt n r).surjective x
  refine ((witt n r).toLinearMap.continuous_of_finiteDimensional.comp
    ((continuous_scale v.1).prodMk (continuous_const (y := v.2)))).congr ?_
  intro a
  change witt n r (GenuineCartan.scale a v.1,v.2) =
    (OrthogonalCartan.matrix B (OrthogonalCartan.includeH d hl B a)).val (witt n r v)
  rw [OrthogonalCartan.projects]
  exact (OrthogonalCartan.diagonal_witt a v).symm

include e in
theorem embedding : IsClosedEmbedding (OrthogonalCartan.includeH d hl B) :=
  (FineRefine.minimal_closed (restricted S) F e
    (FineMatrix.Native.restricted_coefficients S)).isClosedEmbedding_subtypeVal.comp
      (closed_torus (cartan d hl B e) (continuous d hl B e)
        (PrincipalFlag.Ordinary.continuous d hl B e))

def decomposition : (Torus n × (cartan d hl B e).kernel) ≃ₜ minimal (restricted S) F e :=
  product (cartan d hl B e) (continuous d hl B e) (PrincipalFlag.Ordinary.continuous d hl B e)

end Ordinary

end BMSZ.Theory.FlagTopology
