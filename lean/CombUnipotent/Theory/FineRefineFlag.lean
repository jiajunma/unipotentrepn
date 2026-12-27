import CombUnipotent.Theory.FineRefineDiagonal

/-! # The real minimal flag inside the prescribed block flag -/

noncomputable section

namespace BMSZ.Theory.FineRefine
open BMSZ.Orbit
open GoodUnitary (Slots)
open GLUnitary (standard Piece project)
open GLPrincipal (upper)
open Counting Counting.BlockSigns FineMatrix FineCartan
open scoped Classical Matrix

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {n : ℕ} {b : DualPart}
variable (D : Model C G) (F : Frame C n) (e : Fin n ≃ Slots b)

/-- The block quotient of the original classical parabolic. -/
def blocks := (project b ℝ).comp (D.levi F e)

/-- The inverse image of the product of upper triangular groups,
viewed as a subgroup of the actual ambient group. -/
def minimal : Subgroup G :=
  ((upper b).comap (blocks D F e)).map (D.parabolic F e).subtype

theorem le : minimal D F e ≤ D.parabolic F e := Subgroup.map_subtype_le _

theorem mem_minimal (q : D.parabolic F e) :
    q.val ∈ minimal D F e ↔ Thin (D.levi F e q) := by
  change q ∈ (minimal D F e).comap (D.parabolic F e).subtype ↔ _
  rw [minimal,Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _)]
  rfl

/-- Inclusion of the actual refined parabolic in the inducing parabolic. -/
def inclusion := Subgroup.inclusion (le D F e)

/-- The refined group maps to the same product Borel on which the
GL principal-series parameter and quotient were constructed. -/
def factors : minimal D F e →* upper b where
  toFun g := ⟨blocks D F e (inclusion D F e g),
    (mem_minimal D F e (inclusion D F e g)).mp g.property⟩
  map_one' := Subtype.ext (map_one ((blocks D F e).comp (inclusion D F e)))
  map_mul' _ _ := Subtype.ext (map_mul ((blocks D F e).comp (inclusion D F e)) _ _)

theorem factors_eq :
    (upper b).subtype.comp (factors D F e) = (blocks D F e).comp (inclusion D F e) := rfl

variable [TopologicalSpace G] [IsTopologicalGroup G] (hc : D.Coefficients)
include hc

theorem blocks_continuous : Continuous (blocks D F e) :=
  continuous_pi fun j ↦ (GLUnitary.block_continuous b j).comp (D.levi_continuous F e hc)

theorem minimal_closed : IsClosed (minimal D F e : Set G) := by
  have hm := (D.parabolic_closed F e hc).isClosedEmbedding_subtypeVal
  rw [minimal,Subgroup.coe_map]
  exact hm.isClosed_iff_image_isClosed.mp
    ((FineSections.upper_closed b).preimage (blocks_continuous D F e hc))

theorem factors_continuous : Continuous (factors D F e) := by
  apply continuous_induced_rng.mpr
  exact (blocks_continuous D F e hc).comp (continuous_subtypeVal.subtype_mk _)

end BMSZ.Theory.FineRefine
