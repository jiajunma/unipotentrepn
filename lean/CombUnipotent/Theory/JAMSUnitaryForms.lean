import CombUnipotent.Theory.JAMSSignatureMetric

/-! # Recognition of the group and Lie equations for the given Hermitian form -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis
open scoped ComplexConjugate Matrix.Norms.Operator
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.UnitaryFock.Opposition

theorem unitary_of_metric {g : GroupLabel} {A : Sq g} (h : Aᴴ * metric g * A = metric g) :
    Signature.Unitary g A := by
  intro v w
  rw [signature_pairing, signature_pairing]
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
  rw [Matrix.mulVec_mulVec v (metric g) A,
    Matrix.mulVec_mulVec v Aᴴ (metric g * A)]
  rw [← mul_assoc, h]

theorem metric_of_unitary {g : GroupLabel} {A : Sq g} (h : Signature.Unitary g A) :
    Aᴴ * metric g * A = metric g := by
  rw [mul_assoc]
  exact BMSZ.UnitaryFock.Opposition.metric_eq h

theorem signature_adjoint_involutive {g : GroupLabel} (A : Sq g) :
    formAdjoint g (formAdjoint g A) = A := by
  simp only [formAdjoint, Matrix.conjTranspose_mul, signature_metric_star,
    Matrix.conjTranspose_conjTranspose]
  calc
    _ = (metric g * metric g) * A * (metric g * metric g) := by
          simp only [Matrix.mul_assoc]
    _ = A := by
          simp only [signature_metric_square, one_mul, mul_one]

theorem skew_iff_adjoint {g : GroupLabel} (A : Sq g) :
    formSkew g A ↔ formAdjoint g A = -A := by
  constructor
  · intro h
    unfold formSkew at h
    unfold formAdjoint
    have hA : A = -(metric g * Aᴴ * metric g) := by
      calc
        A = (metric g * metric g) * A := by
          rw [signature_metric_square, one_mul]
        _ = metric g * (metric g * A) := by noncomm_ring
        _ = metric g * ((-Aᴴ) * metric g) :=
          congrArg (fun X : Sq g => metric g * X) h
        _ = -(metric g * Aᴴ * metric g) := by noncomm_ring
    simpa using (congrArg (fun x : Sq g => -x) hA).symm
  · intro h
    unfold formAdjoint at h
    unfold formSkew
    have hA : A = -(metric g * Aᴴ * metric g) := by
      simpa using (congrArg (fun x : Sq g => -x) h).symm
    calc
      metric g * A = metric g * (-(metric g * Aᴴ * metric g)) :=
        congrArg (fun X : Sq g => metric g * X) hA
      _ = -((metric g * metric g) * Aᴴ * metric g) := by noncomm_ring
      _ = (-Aᴴ) * metric g := by
        rw [signature_metric_square, one_mul, neg_mul]

theorem unitary_real_line {g : GroupLabel} {A : Sq g} (h : formSkew g A) :
    ∀ t : ℝ, metric g * (t • A) = -((t • A)ᴴ * metric g) := by
  intro t
  simpa only [formSkew, neg_mul] using skew_real_smul h t

end BMSZ.Theory.Paper.JAMS.Family
