import CombUnipotent.Theory.JAMSUnitarySpans
import CombUnipotent.Fock.OppositionProjection

/-! # The unitary matrix projection and its signature adjoint -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis
open scoped ComplexConjugate Matrix.Norms.Operator
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.UnitaryFock.Opposition

theorem unitary_projection_continuous (g : GroupLabel) :
    Continuous (Signature.projection g) := by
  change Continuous (fun x : Signature.group g ↦ x.val.1.val)
  exact Units.continuous_val.comp (continuous_fst.comp continuous_subtype_val)

theorem unitary_projection_inverse {g : GroupLabel} (x : Signature.group g) :
    formAdjoint g (Signature.projection g x) = Signature.projection g x⁻¹ := by
  have hAB : Signature.projection g x * Signature.projection g x⁻¹ = 1 := by
    rw [← map_mul]
    simp
  have hform : (Signature.projection g x)ᴴ * metric g * Signature.projection g x = metric g :=
    metric_of_unitary (Signature.form_preserved x)
  have hadj : formAdjoint g (Signature.projection g x) * Signature.projection g x = 1 := by
    change (metric g * (Signature.projection g x)ᴴ * metric g) * Signature.projection g x = 1
    calc
      (metric g * (Signature.projection g x)ᴴ * metric g) * Signature.projection g x =
          metric g * ((Signature.projection g x)ᴴ * metric g * Signature.projection g x) := by
            simp only [mul_assoc]
      _ = metric g * metric g := by rw [hform]
      _ = 1 := signature_metric_square g
  have h := congrArg (fun M => M * Signature.projection g x⁻¹) hadj
  simpa only [mul_assoc, hAB, one_mul, mul_one] using h

theorem unitary_skew_add {g : GroupLabel} {X Y : Sq g} (hx : formSkew g X) (hy : formSkew g Y) :
    formSkew g (X + Y) := by
  rw [skew_iff_adjoint] at hx hy ⊢
  rw [signature_adjoint_add, hx, hy, neg_add]

end BMSZ.Theory.Paper.JAMS.Family
