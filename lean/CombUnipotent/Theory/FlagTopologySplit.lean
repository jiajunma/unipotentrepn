import CombUnipotent.Theory.FlagTopologyMatrix

/-! # The product homeomorphism from a continuous Cartan retraction -/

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

open PrincipalFlag (Projection)

variable {P H : Type} [Group P] [Group H]
    [TopologicalSpace P] [TopologicalSpace H]
    {ι : H →* P} (p : Projection ι) (hi : Continuous ι) (hp : Continuous p.torus)

include hp in
theorem closed_kernel [T2Space H] : IsClosed (p.kernel : Set P) :=
  isClosed_eq hp continuous_const

include hi hp in
theorem closed_torus [T2Space P] : IsClosedEmbedding ι :=
  Function.LeftInverse.isClosedEmbedding p.restricts hp hi

variable [IsTopologicalGroup P]

include hi hp in
theorem continuous_remove : Continuous p.remove :=
  ((hi.comp hp).inv.mul continuous_id).subtype_mk _

def product : (H × p.kernel) ≃ₜ P where
  toEquiv := p.decompose
  continuous_toFun := (hi.comp continuous_fst).mul (continuous_subtypeVal.comp continuous_snd)
  continuous_invFun := hp.prodMk (continuous_remove p hi hp)

theorem product_apply (a : H) (u : p.kernel) : product p hi hp (a,u) = ι a * u.val := rfl

end BMSZ.Theory.FlagTopology
