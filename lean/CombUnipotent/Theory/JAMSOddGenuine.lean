import CombUnipotent.Theory.JAMSScalarCoordinates
import CombUnipotent.Theory.JAMSCompact
import CombUnipotent.Theory.TypeAPacketDeck

/-! # Normalization in every positive dimension and the odd genuine obstruction -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Orbit UnitaryLift ScalarCircle UnitaryFock UnitaryFock.Covariant
open scoped Real

/-- Every operator of a positive dimensional special unitary action
has a representative with determinant and phase both one. -/
theorem unitary_normalize {cv : Bool} {z : Signs} {xs : DualPart}
    {X : Action (Unitary cv z)} (h : SpecialUnitary cv z xs X)
    (hn : 0 < z.1 + z.2) (x : Unitary cv z) :
    ∃ y : Unitary cv z, (Signature.projection _ y).det = 1 ∧
      Signature.scalar _ y = 1 ∧ X.act y = X.act x := by
  obtain ⟨c, hc, hm, hp⟩ := lifted_circle (cv, z)
  obtain ⟨t, ht, he⟩ := match_coordinates (g := (cv, z)) hn x
  have hd : (Signature.projection _ (c t)).det = (Signature.projection _ x).det := by
    rw [hm, scalar_det, ht]
  refine ⟨(c t)⁻¹ * x, ?_, unit_value_cancel (Signature.scalar _) _ _ ((hp t).trans he),
    action_cancel_left X.act _ _ (scalar_action_trivial h.1 c hc hm t)⟩
  exact scalar_det_cancel (c t).val.1 x.val.1 hd

/-- At time π the lift of the scalar path is the nonidentity deck
element in odd total dimension. The differential forces trivial action. -/
theorem no_odd_genuine {z : Signs} {xs : DualPart} {X : Action (Unitary true z)}
    (h : SpecialUnitary true z xs X) (ho : (z.1 + z.2) % 2 = 1) : False := by
  obtain ⟨c, hc, hm, hp⟩ := lifted_circle (true, z)
  obtain ⟨hmπ, hpπ⟩ := deck_time ho
  have he : c π = TypeAPacket.centerSign z := by
    apply Signature.group_ext
    · rw [hm, hmπ, map_one]
      rfl
    · exact (hp π).trans hpπ
  have hz := scalar_action_trivial h.1 c hc hm π
  rw [he] at hz
  have hn : Nontrivial X.V := h.1.2.1.1
  have hs : ∀ v, X.act (TypeAPacket.centerSign z) v = -v :=
    (TypeAPacket.cover_genuine (MulEquiv.refl (Unitary true z)) X).mp h.2
  rw [hz] at hs
  exact genuine_contradiction (V := X.V) hs

/-- The parity restriction is only on the determinant cover. -/
def ParityUnitaryStatement : Prop :=
  ∀ (cv : Bool) (z : Signs), 0 < z.1 → 0 < z.2 → (cv = true → (z.1 + z.2) % 2 = 0) →
    ∀ (xs : DualPart) (X : Action (Unitary cv z)), SpecialUnitary cv z xs X → Unitarizable X

theorem unitary_iff_parity : UnitaryStatement ↔ ParityUnitaryStatement := by
  rw [unitary_iff_indefinite]
  refine ⟨fun h cv z hp hq _ ↦ h cv z hp hq, ?_⟩
  intro h cv z hp hq xs X hx
  refine h cv z hp hq ?_ xs X hx
  rintro rfl
  by_contra hn
  exact no_odd_genuine hx (by omega)

end BMSZ.Theory.Paper.JAMS
