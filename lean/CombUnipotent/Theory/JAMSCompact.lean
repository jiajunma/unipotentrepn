import CombUnipotent.Theory.JAMSUnitarity
import CombUnipotent.Theory.JAMSCompactAction
import CombUnipotent.Theory.JAMSDefinite

/-! # Theorem 2.1 on all definite unitary signatures, including the determinant cover -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Orbit UnitaryLift

theorem specialA_compact_image {G K : Type} [Group G] [Group K] [TopologicalSpace G]
    [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
    {n : ℕ} {m : G → Mat n} {xs : DualPart} {X : Action G} (h : SpecialA m xs X)
    (i : K →* G) (hi : Continuous i) (hall : ∀ g, ∃ a, X.act g = X.act (i a)) :
    Unitarizable X := by
  obtain ⟨_, hs, _, ⟨hp, hf, hc, ho, _⟩, _⟩ := h
  exact CompactRow.compact_image_unitary X i hs hc (fun v ↦ (ho v).comp hi) hall

/-- Restrict the two unitary rows to the definite signatures. This includes
the two zero-dimensional groups and every partition admitted by (2.2). -/
theorem compact_unitary (cv : Bool) (z : Signs) (hz : z.1 = 0 ∨ z.2 = 0)
    (xs : DualPart) (X : Action (Unitary cv z)) (h : SpecialUnitary cv z xs X) :
    Unitarizable X := by
  have : CompactSpace (Unitary cv z) :=
    CompactRow.signature_group_compact (g := (cv, z)) hz
  exact specialA_compact_image h.1 (MonoidHom.id (Unitary cv z)) continuous_id
    (fun g ↦ ⟨g, rfl⟩)

/-- The remaining ordinary and genuine unitary assertions, on the original actions. -/
def IndefiniteUnitaryStatement : Prop :=
  ∀ (cv : Bool) (z : Signs), 0 < z.1 → 0 < z.2 →
    ∀ (xs : DualPart) (X : Action (Unitary cv z)), SpecialUnitary cv z xs X → Unitarizable X

theorem unitary_iff_indefinite : UnitaryStatement ↔ IndefiniteUnitaryStatement := by
  refine ⟨fun h cv z _ _ ↦ h cv z, ?_⟩
  intro h cv z xs X hx
  by_cases hz : z.1 = 0 ∨ z.2 = 0
  · exact compact_unitary cv z hz xs X hx
  · exact h cv z (by omega) (by omega) xs X hx

end BMSZ.Theory.Paper.JAMS
