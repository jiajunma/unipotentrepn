import CombUnipotent.Theory.SiegelInfinitesimalAmbient

/-! # One-parameter groups preserving the defining compact form -/

noncomputable section

namespace BMSZ.Theory.SiegelInfinitesimal
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet
open SiegelPolynomial SiegelHighest
open scoped ContDiff

variable {m n : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {f g : H Q → ℂ}

variable {P : Mat m → ℂ} {X Y Z : Mat m}

open NormedSpace

structure Real (Q : Form (Fin m) b) (X : Mat m) : Prop where
  unitary : Q.sharp X = Xᴴ
  skew : Q.sharp X = -X

namespace Real
variable (h : Real Q X)

theorem exp_add (X : Mat m) (s t : ℝ) :
    exp ((s+t) • X) = exp (s • X) * exp (t • X) := by
  rw [add_smul]
  exact exp_add_of_commute (((Commute.refl X).smul_left s).smul_right t)

include h in
theorem det (t : ℝ) : (exp (t • X)).det = 1 := by
  rw [← add_halves t,exp_add,Matrix.det_mul]
  exact SiegelTranslate.isometry_det (SiegelCompact.compact_exp Q X h.unitary h.skew _)

def curve (t : ℝ) : H Q :=
  ⟨exp (t • X),SiegelCompact.compact_exp Q X h.unitary h.skew t,fun _ ↦ h.det t⟩

theorem zero : h.curve 0 = 1 := by
  apply Subtype.ext
  change exp ((0:ℝ) • X) = 1
  rw [zero_smul,exp_zero]

theorem add (s t : ℝ) : h.curve (s+t) = h.curve s * h.curve t :=
  Subtype.ext (exp_add X s t)

theorem tangent : HasDerivAt (fun t : ℝ ↦ (h.curve t).val) X 0 := by
  simpa only [curve,zero_smul,exp_zero,one_mul] using! hasDerivAt_exp_smul_const X (0:ℝ)

end Real

end BMSZ.Theory.SiegelInfinitesimal
