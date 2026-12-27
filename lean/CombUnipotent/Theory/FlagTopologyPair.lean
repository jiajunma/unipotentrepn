import CombUnipotent.Theory.FlagTopologyMatrix

/-! # The defining projection and the parabolic phase form a closed embedding -/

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

variable {P H T : Type} [TopologicalSpace P] [TopologicalSpace H] [T2Space H]
  [TopologicalSpace T] [T2Space T]

theorem pair_embedding (f : P → H) (hf : IsProperMap f)
    (k : P → T) (hk : Continuous k)
    (h : ∀ x y, f x = f y → k x = k y → x = y) :
    IsClosedEmbedding (fun x ↦ (f x,k x)) := by
  have hc := hf.continuous.prodMk hk
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap hc ?_ ?_
  · exact fun {x y} he ↦ h x y (congrArg Prod.fst he) (congrArg Prod.snd he)
  exact (isProperMap_of_comp_of_t2 hc continuous_fst hf).isClosedMap

open PrincipalFlag.Cover (root separate)
variable {S : ClassicalGroup} {n : ℕ} {b : DualPart} {F : Frame S.space n} {e : Fin n ≃ Slots b}
  (d : S.CoverData) (hm : S.sig.kind = .M) (B : GenuineCartan.Basis F)
  (u : (full S).Lift F e (character S d))

def pair (g : minimal (full S) F e) := (S.native.cover.proj g.val,(root u g : ℂ))

include hm B in
theorem covered_embedding : IsClosedEmbedding (pair d u) := by
  have hq := FineRefine.minimal_closed (full S) F e (FineMatrix.Native.full_coefficients _)
  have hi : Continuous (inclusion (full S) F e) := continuous_subtypeVal.subtype_mk _
  refine pair_embedding _ (S.native.cover.proper.comp hq.isClosedEmbedding_subtypeVal.isProperMap) _
    (GLUnitary.chi_continuous.comp (u.cont.comp hi)) ?_
  exact fun x y he hz ↦ separate d hm B u x y (congrArg S.matrix.rep he) hz

end BMSZ.Theory.FlagTopology
