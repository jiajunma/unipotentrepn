import CombUnipotent.Symmetric.MarkedDiagonalGroup
import CombUnipotent.Symmetric.MarkedDetCover
import CombUnipotent.CountingProof.StandardGroups

/-!
# The subgroup on the individual lines in a unitary standard space

The incidence condition records which lines pair nontrivially. The diagonal
subgroup depends on this incidence, independently of the signs on single lines.
-/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Module Standard Orbit Frame
open scoped ComplexConjugate

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

def UnitaryFrame (x : Marked n) (X : UnitaryData V) (B : Basis (Fin n) ℂ V) : Prop :=
  ∀ i j, X.form.B (B i) (B j) ≠ 0 ↔ i = x.partner j

theorem unitary_basis_iff (X : UnitaryData V) (B : Basis (Fin n) ℂ V) (g : V ≃ₗ[ℂ] V) :
    g ∈ X.group ↔ ∀ i j, X.form.B (g (B i)) (g (B j)) = X.form.B (B i) (B j) := by
  constructor
  · exact fun h i j ↦ h _ _
  · intro h v w
    have he (j : Fin n) : (X.form.left (g (B j))).comp g.toLinearMap = X.form.left (B j) :=
      B.ext fun i ↦ h i j
    have hl (i : Fin n) : X.form.B (g w) (g (B i)) = X.form.B w (B i) :=
      DFunLike.congr_fun (he i) w
    have hr : (X.form.left (g w)).comp g.toLinearMap = X.form.left w :=
      B.ext fun i ↦ by
        change X.form.B (g (B i)) (g w) = X.form.B (B i) w
        rw [← X.form.herm, ← X.form.herm w, hl]
    exact DFunLike.congr_fun hr v

namespace UnitaryFrame

variable {x : Marked n} {B : Basis (Fin n) ℂ V} {X : UnitaryData V} (h : x.UnitaryFrame X B)
include h

theorem mem_iff (z : Fin n → ℂˣ) : diag B z ∈ X.group ↔ z ∈ x.torus true := by
  rw [unitary_basis_iff X B]
  simp only [diag_apply, X.form.smul, X.form.smul_right, ← mul_assoc]
  constructor
  · intro he i
    have hn := (h (x.partner i) i).mpr rfl
    apply eq_inv_of_mul_eq_one_left
    exact mul_right_cancel₀ hn (show
      (z (x.partner i) : ℂ) * conj (z i : ℂ) * X.form.B (B (x.partner i)) (B i) =
        1 * X.form.B (B (x.partner i)) (B i) from (he _ _).trans (one_mul _).symm)
  · intro hz i j
    by_cases hij : i = x.partner j
    · subst i
      have he : (z (x.partner j) : ℂ) = (conj (z j : ℂ))⁻¹ := hz j
      rw [he, inv_mul_cancel₀ (by simpa using (z j).ne_zero), one_mul]
    · have he : X.form.B (B i) (B j) = 0 := by
        by_contra hne
        exact hij ((h i j).mp hne)
      rw [he, mul_zero]

def unitaryEquiv : x.torus true ≃* lineGroup B X.group.subtype :=
  diagonalEquiv h.mem_iff

theorem unitary_apply (z : x.torus true) (i : Fin n) :
    (h.unitaryEquiv z).val.val (B i) = values z i • B i := diag_apply B z.val i

theorem unitary_det (z : x.torus true) :
    LinearEquiv.det (h.unitaryEquiv z).val.val = x.determinant z := by
  apply Units.ext
  rw [determinant_val]
  exact diag_det B z.val

end UnitaryFrame

end BMSZ.Counting.Symmetric.Marked
