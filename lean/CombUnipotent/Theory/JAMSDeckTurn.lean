import CombUnipotent.Theory.JAMSDeckAxis

/-! # The first and second return on a signed coordinate -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Analysis BMSZ.Theory.UnitaryLift
open BMSZ.Theory.Paper.JAMS.Minimal BMSZ.Theory.Paper.JAMS.ScalarCircle
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant
open scoped Matrix.Norms.Operator Real

theorem coordinate_deck_direction {z : Signs} (i : Signature.Axis (true, z)) :
    ∃ c : ℝ → Unitary true z, OpenCell.Compact.Direction c ∧ (∀ t, Signature.projection (true,
      z) (c t) = (realUnitExp (t • (Complex.I • (single i i 1 : Signature.Sq (true, z))))).val)
      ∧ (∀ t, Signature.scalar (true, z) (c t) = (realUnitExp (t • (Complex.I / 2))).val) ∧ c (2
      * π) = TypeAPacket.centerSign z ∧ c (4 * π) = 1 := by
  obtain ⟨c, hc, hm, hp⟩ := skew_exp_lift (coordinate_form_skew i)
  have ht : c (2 * π) = TypeAPacket.centerSign z :=
    deck_return_coordinates (c _) ((hm _).trans (coordinate_matrix_return i))
      ((hp _).trans (half_turn_phase _ (coordinate_phase_slope i)))
  refine ⟨c, hc, hm, ?_, ht, deck_second_return c hc ht⟩
  intro t
  rw [hp t, coordinate_phase_slope i]

theorem deck_full_period {z : Signs} (c : ℝ → Unitary true z) (hc : OpenCell.Compact.Direction c)
    (ht : c (2 * π) = TypeAPacket.centerSign z) (t : ℝ) :
    c (4 * π + t) = c t := by rw [hc.add, deck_second_return c hc ht, one_mul]

theorem deck_projection_period {z : Signs} (c : ℝ → Unitary true z) (hc :
    OpenCell.Compact.Direction c) (ht : c (2 * π) = TypeAPacket.centerSign z) (t : ℝ) :
    Signature.projection (true, z) (c (2 * π + t)) = Signature.projection (true, z) (c t) := by
  rw [hc.add, ht, map_mul]
  change (1 : Signature.Sq (true, z)) * Signature.projection (true, z) (c t) = _
  exact one_mul _

theorem deck_scalar_antiperiod {z : Signs} (c : ℝ → Unitary true z) (hc :
    OpenCell.Compact.Direction c) (ht : c (2 * π) = TypeAPacket.centerSign z) (t : ℝ) :
    Signature.scalar (true, z) (c (2 * π + t)) = -Signature.scalar (true, z) (c t) := by
  rw [hc.add, ht, map_mul]
  change (-1 : ℂ) * Signature.scalar (true, z) (c t) = _
  exact neg_one_mul _

theorem genuine_action_not_periodic {z : Signs} {xs : DualPart} {X : Action (Unitary true z)} (h :
    SpecialUnitary true z xs X) (c : ℝ → Unitary true z) (hc : OpenCell.Compact.Direction c) (ht :
    c (2 * π) = TypeAPacket.centerSign z) (t : ℝ) :
    X.act (c (2 * π + t)) ≠ X.act (c t) := by
  intro he
  rw [hc.add, ht, map_mul] at he
  apply deck_operator_ne_one h
  have hinv : X.act (c t) * X.act ((c t)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  calc
    X.act (TypeAPacket.centerSign z) =
        X.act (TypeAPacket.centerSign z) *
          (X.act (c t) * X.act ((c t)⁻¹)) := by
            rw [hinv, mul_one]
    _ = (X.act (TypeAPacket.centerSign z) * X.act (c t)) *
          X.act ((c t)⁻¹) := (mul_assoc _ _ _).symm
    _ = X.act (c t) * X.act ((c t)⁻¹) := by rw [he]
    _ = 1 := hinv

theorem genuine_no_constant_vector {z : Signs} {xs : DualPart} {X : Action (Unitary true z)} (h :
    SpecialUnitary true z xs X) (c : ℝ → Unitary true z) (hc : OpenCell.Compact.Direction c) (ht :
    c (2 * π) = TypeAPacket.centerSign z) (v : X.V) (hv : ∀ t, X.act (c t) v = v) :
    v = 0 := by
  apply genuine_fixed_zero h v
  rw [← ht]
  exact hv (2 * π)

theorem genuine_no_periodic_vector {z : Signs} {xs : DualPart} {X : Action (Unitary true z)} (h :
    SpecialUnitary true z xs X) (c : ℝ → Unitary true z) (hc : OpenCell.Compact.Direction c) (ht :
    c (2 * π) = TypeAPacket.centerSign z) (v : X.V) (hv : ∀ t, X.act (c (2 * π + t)) v = X.act (c
    t) v) :
    v = 0 := by
  have hc0 : c 0 = 1 := by
    have hmul : c 0 * c 0 = c 0 * 1 := by
      calc
        c 0 * c 0 = c (0 + 0) := (hc.add 0 0).symm
        _ = c 0 := by rw [zero_add]
        _ = c 0 * 1 := (mul_one (c 0)).symm
    exact mul_left_cancel hmul
  apply genuine_fixed_zero h v
  simpa [ht, hc0] using hv 0

theorem genuine_no_projection_descent {z : Signs} {xs : DualPart} {X : Action (Unitary true z)} (h
    : SpecialUnitary true z xs X) :
    ¬ ∀ g k : Unitary true z, Signature.projection (true, z) g = Signature.projection (true, z)
      k → X.act g = X.act k := by
  intro hd
  apply deck_operator_ne_one h
  have he : Signature.projection (true, z) (TypeAPacket.centerSign z) = Signature.projection (true, z) 1 := by
    rw [map_one]
    rfl
  exact (hd _ _ he).trans (map_one X.act)

theorem genuine_nonzero_along_turn {z : Signs} {xs : DualPart} {X : Action (Unitary true z)} (h :
    SpecialUnitary true z xs X) (c : ℝ → Unitary true z) (hc : OpenCell.Compact.Direction c) (ht :
    c (2 * π) = TypeAPacket.centerSign z) {d : Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V}
    (hd : Differentiates unitaryMatrix X d) :
    ∃ x : Family.linear.Lie (z.1 + z.2), d (ι ℂ x) ≠ 0 := by
  by_contra he
  push_neg at he
  have h0 := specialA_zero_on_direction h.1 hd he c hc (2 * π)
  rw [ht] at h0
  exact deck_operator_ne_one h h0

theorem genuine_size_zero_parameter {z : Signs} {xs : DualPart} {X : Action (Unitary true z)} (h :
    SpecialUnitary true z xs X) (hz : z.1 + z.2 = 0) :
    xs = [] := by
  obtain ⟨_, hp, hs⟩ := (Counting.ComplexGroups.valid_A _ _).mp h.1.1
  have he := hs.trans hz
  cases xs with
  | nil => rfl
  | cons x xs =>
      have hx := hp x (by simp)
      rw [List.sum_cons] at he
      exfalso
      omega

end BMSZ.Theory.Paper.JAMS.Family
