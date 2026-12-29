import CombUnipotent.Theory.JAMSUnitaryPhase
import CombUnipotent.Theory.JAMSUnitaryForms
import CombUnipotent.Theory.JAMSPacket
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # Lifted one-parameter subgroups and the imaginary skew part -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis
open scoped ComplexConjugate Matrix.Norms.Operator
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.UnitaryFock.Opposition

theorem skew_exp_lift {g : GroupLabel} {A : Sq g} (hA : formSkew g A) :
    ∃ c : ℝ → ↥(Signature.group g), OpenCell.Compact.Direction c ∧ (∀ t, Signature.projection g
      (c t) = (realUnitExp (t • A)).val) ∧ (∀ t, Signature.scalar g (c t) = (realUnitExp (t •
      phaseSlope g A)).val) := by
  refine lift_unitary_path
    (p := fun t : ℝ => realUnitExp (t • A))
    (q := fun t : ℝ => realUnitExp (t • phaseSlope g A))
    (real_line A) (real_line (phaseSlope g A)) ?_ ?_
  · intro t
    apply unitary_of_metric
    exact skew_exp_metric (skew_real_smul hA t)
  · intro t
    exact unit_phase_coordinate A t

theorem signature_adjoint_sub {g : GroupLabel} (A B : Sq g) :
    formAdjoint g (A - B) = formAdjoint g A - formAdjoint g B := by
  unfold formAdjoint
  rw [Matrix.conjTranspose_sub, mul_sub, sub_mul]

theorem skew_parts_sum {g : GroupLabel} (A : Sq g) :
    (1/2 : ℂ) • (A - formAdjoint g A) + Complex.I • ((-Complex.I/2 : ℂ) • (A + formAdjoint g A))
      = A := by
  rw [smul_smul]
  have h : Complex.I * (-Complex.I / 2 : ℂ) = (1 / 2 : ℂ) := by
    rw [← mul_div_assoc, mul_neg, Complex.I_mul_I, neg_neg]
  rw [h]
  module

end BMSZ.Theory.Paper.JAMS.Family
