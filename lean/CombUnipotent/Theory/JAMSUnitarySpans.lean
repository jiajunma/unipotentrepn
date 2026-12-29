import CombUnipotent.Theory.JAMSUnitaryProjection
import CombUnipotent.Theory.JAMSSkewDirections
import CombUnipotent.Theory.JAMSTangentSpan

/-! # Full complex tangent span on both unitary groups -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis
open scoped ComplexConjugate Matrix.Norms.Operator
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.UnitaryFock.Opposition
open BMSZ.Orbit BMSZ.Theory.Paper.JAMS

theorem unitary_spans (cv : Bool) (s : BMSZ.Orbit.Signs) :
    spansLie Family.linear (unitaryMatrix (cv := cv) (z := s)) := by
  apply spans_two_directions
  intro Z
  let E : Sq (cv, s) ≃ₗ[ℂ] Mat (s.1 + s.2) :=
    Matrix.reindexLinearEquiv ℂ ℂ finSumFinEquiv finSumFinEquiv
  obtain ⟨A, rfl⟩ := E.surjective Z
  refine ⟨E ((1/2 : ℂ) • (A - formAdjoint (cv, s) A)),
    E ((-Complex.I/2 : ℂ) • (A + formAdjoint (cv, s) A)), ?_, ?_, ?_⟩
  · exact unitary_skew_direction (skew_real_part (g := (cv, s)) A)
  · exact unitary_skew_direction (skew_imaginary_part (g := (cv, s)) A)
  · rw [← _root_.map_smul, ← _root_.map_add]
    exact congrArg E (skew_parts_sum (g := (cv, s)) A)

theorem unitary_skew_decomposition {g : GroupLabel} (A : Sq g) :
    ∃ X Y : Sq g, formSkew g X ∧ formSkew g Y ∧ X + Complex.I • Y = A := by
  refine ⟨(1 / 2 : ℂ) • (A - formAdjoint g A), (-Complex.I / 2 : ℂ) • (A + formAdjoint g A),
    skew_real_part A, skew_imaginary_part A, ?_⟩
  exact skew_parts_sum A

theorem unitary_tangent_real_form {g : GroupLabel} {A B : Sq g} (ha : formSkew g A) (hb : formSkew
    g B) (h : A + Complex.I • B = 0) :
    A = 0 ∧ B = 0 := by
  have ha' : formAdjoint g A = -A := (skew_iff_adjoint A).mp ha
  have hb' : formAdjoint g B = -B := (skew_iff_adjoint B).mp hb
  have h0 : formAdjoint g (0 : Sq g) = 0 := by
    simp [formAdjoint]
  have h' := congrArg (formAdjoint g) h
  rw [signature_adjoint_add, signature_adjoint_smul, h0, ha', hb',
    Complex.conj_I] at h'
  simp only [neg_smul, smul_neg, neg_neg] at h'
  have hA : A = 0 := by
    apply Matrix.ext
    intro i j
    change A i j = 0
    have h1 := congrArg (fun M : Sq g => M i j) h
    have h2 := congrArg (fun M : Sq g => M i j) h'
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      Matrix.neg_apply, smul_eq_mul] at h1 h2
    linear_combination (1 / 2 : ℂ) * h1 - (1 / 2 : ℂ) * h2
  rw [hA, zero_add] at h
  have hB : B = 0 := by
    apply Matrix.ext
    intro i j
    change B i j = 0
    have hb0 := congrArg (fun M : Sq g => M i j) h
    simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hb0
    exact (mul_eq_zero.mp hb0).resolve_left Complex.I_ne_zero
  exact ⟨hA, hB⟩

end BMSZ.Theory.Paper.JAMS.Family
