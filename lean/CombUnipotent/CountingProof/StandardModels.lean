import CombUnipotent.CountingProof.VolumeExistence
import CombUnipotent.CountingProof.StandardProduct

/-! # Models for the ranks in Counting (6.19)

Forget the auxiliary Cartan operator of the four classical matrix models
and use the original form and conjugate-linear map. Comparing the two
Cartan choices by the identity map recovers the specified signature.
-/

noncomputable section

namespace BMSZ.Counting.Standard
open BMSZ.Orbit BMSZ.Analysis Module

variable {s : Kind} {z : Signs} {V : Type*} [AddCommGroup V] [Module ℂ V]

def forget (C : ClassicalSpace V) (h : RowType C s 0) : FormSpace s V where
  B := C.B
  J := C.J
  regular := C.nondegenerate
  swap x y := by rw [C.B_swap, h.sign]; rfl
  square x := by rw [C.J_sq, h.square]; rfl
  real := C.B_J

theorem forget_indices [FiniteDimensional ℂ V] (C : ClassicalSpace V) (h : RowType C s 0) :
    (forget C h).form.indices ⊤ = C.gradingSignature := by
  have he : ClassicalSpace.Preserves C (forget C h).space (LinearEquiv.refl ℂ V) :=
    ⟨h.sign, h.eq_dot, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  exact (forget C h).signature.symm.trans he.signature.symm

/-- The model includes a normalized top wedge in orthogonal type. -/
def model (s : Kind) (z : Signs) : ClassicalData s (RowModel.model s z).V :=
  (forget (RowModel.model s z).space (RowModel.type s z)).orient

theorem model_indices (h : RowOK s z) : (model s z).form.indices ⊤ = z :=
  (forget_indices _ (RowModel.type s z)).trans (RowModel.signature h)

theorem real_ok (z : Signs) : RowOK .D z := by simp [RowOK, oddFree, quaternionic]

/-- The signature of a unitary space can be any ordered pair. -/
def unitaryModel (z : Signs) : UnitaryData (RowModel.model .D z).V :=
  (model .D z).toFormSpace.unitary

theorem unitary_indices (z : Signs) : (unitaryModel z).form.indices ⊤ = z :=
  model_indices (real_ok z)

theorem unitary_dimension (z : Signs) :
    finrank ℂ (RowModel.model .D z).V = z.1 + z.2 :=
  RowModel.dimension (real_ok z)

/-- Complex conjugation on the standard real model. -/
def realModel (n : ℕ) : LinearData false (RowModel.model .D (n, 0)).V :=
  ⟨(model .D (n, 0)).J, (model .D (n, 0)).square⟩

/-- The quaternionic structure, indexed by quaternionic dimension. -/
def quaternionicModel (n : ℕ) : LinearData true (RowModel.model .Dstar (n, n)).V :=
  ⟨(model .Dstar (n, n)).J, (model .Dstar (n, n)).square⟩

theorem quaternionic_dimension (n : ℕ) :
    finrank ℂ (RowModel.model .Dstar (n, n)).V = 2 * n := by
  rw [RowModel.dimension (show RowOK .Dstar (n, n) from rfl), two_mul]

end BMSZ.Counting.Standard
