import CombUnipotent.Theory.SiegelRegularFamily
import CombUnipotent.Theory.SiegelPrincipalWordRows

/-! # The compact defining group of a graph component -/

noncomputable section

namespace BMSZ.Theory.SiegelProper
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator
open SiegelGraph
open SiegelBlock
open SiegelLength
open SiegelWitt
open SiegelRotation
open GoodIntegral.Directional Filter Topology
open scoped ContDiff
open SiegelMinor
open SiegelTranslate
open SiegelHighest SiegelJet
open scoped Matrix Matrix.Norms.Operator
open SiegelRegular

variable {m n r N : ℕ} {b : Bool} {Q : Form (Fin m) b} {x : Fin n → ℕ}
  {i j : Fin m} {X Y Z : Mat m}

/-- In the ordinary case take determinant one in the compact
orthogonal group. The quaternionic group is taken in full. -/
abbrev H (Q : Form (Fin m) b) :=
  {Y : Mat m // SiegelWitt.Isometry Q Y ∧ (b = false → Y.det = 1)}

instance group (Q : Form (Fin m) b) : Group (H Q) where
  one := ⟨1,⟨by simp,by rw [Q.value,Matrix.transpose_one,mul_one,Q.left,Matrix.conjTranspose_one]⟩,
    fun _ ↦ Matrix.det_one⟩
  mul Y Z := ⟨Y.val * Z.val,Y.prop.1.mul Z.prop.1,fun hb ↦
    by rw [Matrix.det_mul,Y.prop.2 hb,Z.prop.2 hb,one_mul]⟩
  inv Y := ⟨Y.valᴴ,Y.prop.1.adjoint,fun hb ↦
    by rw [← Y.prop.1.compatible,SiegelTranslate.sharp_det,Y.prop.2 hb]⟩
  one_mul Y := Subtype.ext (one_mul Y.val)
  mul_one Y := Subtype.ext (mul_one Y.val)
  mul_assoc X Y Z := Subtype.ext (mul_assoc X.val Y.val Z.val)
  inv_mul_cancel Y := Subtype.ext Y.prop.1.unitary

theorem mul_val (X Y : H Q) : (X * Y).val = X.val * Y.val := rfl
theorem one_val : (1 : H Q).val = 1 := rfl
theorem inv_val (X : H Q) : (X⁻¹).val = X.valᴴ := rfl

instance topological (Q : Form (Fin m) b) : IsTopologicalGroup (H Q) where
  continuous_mul := by
    change Continuous (fun x : H Q × H Q ↦ x.1 * x.2)
    apply Continuous.subtype_mk
    exact (continuous_subtypeVal.comp continuous_fst).mul
      (continuous_subtypeVal.comp continuous_snd)
  continuous_inv := by
    change Continuous (fun x : H Q ↦ x⁻¹)
    apply Continuous.subtype_mk
    exact continuous_subtypeVal.matrix_conjTranspose

end BMSZ.Theory.SiegelProper
