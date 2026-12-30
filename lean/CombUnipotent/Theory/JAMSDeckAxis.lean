import CombUnipotent.Theory.JAMSOrdinaryCoordinatesProofs
import CombUnipotent.Theory.JAMSOddGenuine
import CombUnipotent.Theory.JAMSFiniteCriterion

/-! # The lift of a single coordinate in the determinant cover -/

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

theorem coordinate_form_skew {z : Signs} (i : Signature.Axis (true, z)) :
    formSkew (true, z) (Complex.I • (single i i 1 : Signature.Sq (true, z))) := by
  rw [formSkew, imaginary_entry_skew, neg_neg, mul_smul_comm, smul_mul_assoc]
  exact congrArg (Complex.I • ·) (signed_single_commute Covariant.sign i i rfl)

theorem coordinate_matrix_return {z : Signs} (i : Signature.Axis (true, z)) :
    (realUnitExp ((2 * π : ℝ) • (Complex.I • (single i i 1 : Signature.Sq (true, z))))).val = 1
      := by
  change NormedSpace.exp ((2 * π : ℝ) • (Complex.I • (single i i 1 : Signature.Sq (true, z)))) = 1
  rw [coordinate_line_diagonal]
  exact coordinate_diagonal_period i

theorem coordinate_phase_slope {z : Signs} (i : Signature.Axis (true, z)) :
    phaseSlope (true, z) (Complex.I • (single i i 1 : Signature.Sq (true, z))) = Complex.I / 2
      := by
  simp [phaseSlope, Matrix.trace_smul, Matrix.trace_single_eq_same, smul_eq_mul]

theorem deck_operator_ne_one {z : Signs} {xs : DualPart} {X : Action (Unitary true z)} (h :
    SpecialUnitary true z xs X) :
    X.act (TypeAPacket.centerSign z) ≠ 1 := by
  intro he
  letI : Nontrivial X.V := h.1.2.1.1
  have hs : ∀ v, X.act (TypeAPacket.centerSign z) v = -v :=
    (TypeAPacket.cover_genuine (MulEquiv.refl (Unitary true z)) X).mp h.2
  rw [he] at hs
  exact genuine_contradiction (V := X.V) hs

theorem deck_return_coordinates {z : Signs} (g : Unitary true z) (hm : Signature.projection (true,
    z) g = 1) (hp : Signature.scalar (true, z) g = -1) :
    g = TypeAPacket.centerSign z := by
  apply Signature.group_ext
  · exact hm
  · exact hp

theorem deck_second_return {z : Signs} (c : ℝ → Unitary true z) (hc : OpenCell.Compact.Direction c)
    (ht : c (2 * π) = TypeAPacket.centerSign z) :
    c (4 * π) = 1 := by
  rw [show (4 : ℝ) * π = 2 * π + 2 * π by ring, hc.add, ht]
  apply Signature.group_ext
  · rw [map_mul, map_one]
    change (1 : Signature.Sq (true, z)) * 1 = 1
    exact one_mul _
  · rw [map_mul, map_one]
    change (-1 : ℂ) * (-1) = 1
    norm_num

theorem genuine_antiperiodic {z : Signs} {xs : DualPart} {X : Action (Unitary true z)} (h :
    SpecialUnitary true z xs X) (c : ℝ → Unitary true z) (hc : OpenCell.Compact.Direction c) (ht :
    c (2 * π) = TypeAPacket.centerSign z) (t : ℝ) (v : X.V) :
    X.act (c (2 * π + t)) v = -X.act (c t) v := by
  rw [hc.add, ht, map_mul]
  change X.act (TypeAPacket.centerSign z) (X.act (c t) v) = _
  exact ((TypeAPacket.cover_genuine (MulEquiv.refl (Unitary true z)) X).mp h.2) (X.act (c t) v)

theorem genuine_fixed_zero {z : Signs} {xs : DualPart} {X : Action (Unitary true z)} (h :
    SpecialUnitary true z xs X) (v : X.V) (hv : X.act (TypeAPacket.centerSign z) v = v) :
    v = 0 := by
  have hs : X.act (TypeAPacket.centerSign z) v = -v :=
    ((TypeAPacket.cover_genuine (MulEquiv.refl (Unitary true z)) X).mp h.2) v
  have e : v = -v := hv.symm.trans hs
  have he : (2 : ℂ) • v = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp e
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

theorem half_turn_phase (w : ℂ) (hw : w = Complex.I / 2) :
    (realUnitExp ((2 * π : ℝ) • w)).val = -1 := by
  subst w
  change (NormedSpace.exp ((2 * π : ℝ) • (Complex.I / 2)) : ℂ) = -1
  rw [← Complex.exp_eq_exp_ℂ, Complex.real_smul, ← Complex.exp_pi_mul_I]
  apply congrArg Complex.exp
  push_cast
  ring

theorem coordinate_exists {z : Signs} (hn : 0 < z.1 + z.2) :
    Nonempty (Signature.Axis (true, z)) := by
  change Nonempty (Fin z.1 ⊕ Fin z.2)
  by_cases hp : 0 < z.1
  · exact ⟨Sum.inl (⟨0, hp⟩ : Fin z.1)⟩
  · have hq : 0 < z.2 := by omega
    exact ⟨Sum.inr (⟨0, hq⟩ : Fin z.2)⟩

end BMSZ.Theory.Paper.JAMS.Family
