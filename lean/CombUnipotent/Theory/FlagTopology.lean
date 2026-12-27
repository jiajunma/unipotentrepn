import CombUnipotent.Theory.FlagTopologyPair
import CombUnipotent.Theory.FlagTopologyOrdinary

/-! # The covered Cartan is closed in the given metaplectic group -/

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

open GenuineCartan (Basis group torus phase native model refined)
open PrincipalFlag.Cover (cartan)
namespace Cover
variable {S : ClassicalGroup} {n : ℕ} {b : DualPart} {F : Frame S.space n}
    (d : S.CoverData) (hm : S.sig.kind = .M) (B : Basis F)
    {e : Fin n ≃ Slots b} (u : (full S).Lift F e (character S d))

theorem continuous : Continuous (refined d hm B u) := by
  apply (covered_embedding d hm B u).isEmbedding.continuous_iff.mpr
  apply Continuous.prodMk
  · apply continuous_of_written B.u
    intro x
    refine ((continuous_scale x).comp continuous_torus).congr ?_
    intro t
    exact congrArg (fun g ↦ g.val x) (PrincipalFlag.Cover.acts d hm B u t).symm
  refine continuous_phase.congr ?_
  intro t
  exact ((native d hm B u).root_lift t).symm

theorem embedding : IsClosedEmbedding (model d hm B u).includeH :=
  (FineRefine.minimal_closed (full S) F e
    (FineMatrix.Native.full_coefficients S)).isClosedEmbedding_subtypeVal.comp
      (closed_torus (cartan d hm B u) (continuous d hm B u)
        (PrincipalFlag.Cover.continuous u (FineMatrix.Native.full_coefficients S)))

def decomposition : (group n × (cartan d hm B u).kernel) ≃ₜ minimal (full S) F e :=
  product (cartan d hm B u) (continuous d hm B u)
    (PrincipalFlag.Cover.continuous u (FineMatrix.Native.full_coefficients S))

end Cover

end BMSZ.Theory.FlagTopology
