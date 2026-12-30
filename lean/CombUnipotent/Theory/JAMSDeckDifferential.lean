import CombUnipotent.Theory.JAMSDeckTurn

/-! # Consequences of the first return for genuine orbits and derivatives -/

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

theorem genuine_multirow {z : Signs} {xs : DualPart} {X : Action (Unitary true z)} (h :
    SpecialUnitary true z xs X) (hn : 0 < z.1 + z.2) :
    2 ≤ xs.length := by
  by_contra hlt
  have hl : xs.length ≤ 1 := by omega
  obtain ⟨d, hd, hz⟩ := single_row_differential h.1 hl
  obtain ⟨i⟩ := coordinate_exists hn
  obtain ⟨c, hc, hm, hp, ht, hf⟩ := coordinate_deck_direction i
  obtain ⟨x, hx⟩ := genuine_nonzero_along_turn h c hc ht hd
  exact hx (hz x)

theorem genuine_no_coordinate_zero {z : Signs} (hz : z.1 + z.2 = 0) :
    IsEmpty (Signature.Axis (true, z)) := by
  change IsEmpty (Fin z.1 ⊕ Fin z.2)
  constructor
  rintro (i | i) <;> have hi := i.isLt <;> omega

theorem genuine_no_invariant {z : Signs} {xs : DualPart} {X : Action (Unitary true z)} (h :
    SpecialUnitary true z xs X) (hn : 0 < z.1 + z.2) (v : X.V) (hv : ∀ c : ℝ → Unitary true z,
    OpenCell.Compact.Direction c → ∀ t, X.act (c t) v = v) :
    v = 0 := by
  obtain ⟨i⟩ := coordinate_exists hn
  obtain ⟨c, hc, hm, hp, ht, hf⟩ := coordinate_deck_direction i
  exact genuine_no_constant_vector h c hc ht v (hv c hc)

theorem genuine_no_matrix_orbit {z : Signs} {xs : DualPart} {X : Action (Unitary true z)} (h :
    SpecialUnitary true z xs X) (hn : 0 < z.1 + z.2) (v : X.V) (hv : ∀ g k : Unitary true z,
    Signature.projection (true, z) g = Signature.projection (true, z) k → X.act g v = X.act k v) :
    v = 0 := by
  obtain ⟨i⟩ := coordinate_exists hn
  obtain ⟨c, hc, hm, hp, ht, hf⟩ := coordinate_deck_direction i
  exact genuine_no_periodic_vector h c hc ht v
    (fun t ↦ hv _ _ (deck_projection_period c hc ht t))

theorem genuine_no_matrix_time {z : Signs} {xs : DualPart} {X : Action (Unitary true z)} (h :
    SpecialUnitary true z xs X) (hn : 0 < z.1 + z.2) :
    ∃ c : ℝ → Unitary true z, OpenCell.Compact.Direction c ∧ ∀ t, Signature.projection (true, z)
      (c (2 * π + t)) = Signature.projection (true, z) (c t) ∧ X.act (c (2 * π + t)) ≠ X.act (c
      t) := by
  obtain ⟨i⟩ := coordinate_exists hn
  obtain ⟨c, hc, hm, hp, ht, hf⟩ := coordinate_deck_direction i
  exact ⟨c, hc, fun t ↦ ⟨deck_projection_period c hc ht t, genuine_action_not_periodic h c hc ht t⟩⟩

theorem genuine_nonzero_lie {z : Signs} {xs : DualPart} {X : Action (Unitary true z)} (h :
    SpecialUnitary true z xs X) (hn : 0 < z.1 + z.2) {d : Family.linear.U (z.1 + z.2) →ₐ[ℂ]
    Module.End ℂ X.V} (hd : Differentiates unitaryMatrix X d) :
    ∃ x : Family.linear.Lie (z.1 + z.2), d (ι ℂ x) ≠ 0 := by
  obtain ⟨i⟩ := coordinate_exists hn
  obtain ⟨c, hc, hm, hp, ht, hf⟩ := coordinate_deck_direction i
  exact genuine_nonzero_along_turn h c hc ht hd

theorem genuine_orbit_antiperiod {z : Signs} {xs : DualPart} {X : Action (Unitary true z)} (h :
    SpecialUnitary true z xs X) (hn : 0 < z.1 + z.2) :
    ∃ c : ℝ → Unitary true z, OpenCell.Compact.Direction c ∧ c (2 * π) = TypeAPacket.centerSign
      z ∧ (∀ t, c (4 * π + t) = c t) ∧ ∀ t v, X.act (c (2 * π + t)) v = -X.act (c t) v := by
  obtain ⟨i⟩ := coordinate_exists hn
  obtain ⟨c, hc, hm, hp, ht, hf⟩ := coordinate_deck_direction i
  exact ⟨c, hc, ht, deck_full_period c hc ht, genuine_antiperiodic h c hc ht⟩

end BMSZ.Theory.Paper.JAMS.Family
