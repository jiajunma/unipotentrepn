import CombUnipotent.Theory.SiegelEigenlineReflection

/-! # An isotropic vector in the span of two orthogonal eigenlines -/

noncomputable section

namespace BMSZ.Theory.SiegelEigenline
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet Matrix
open SiegelInfinitesimal SiegelPropagation

variable {m : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {X Y P : Mat m} {v w : Fin m → ℂ} {z : ℂ}

def null (Q : Form (Fin m) b) (v : Fin m → ℂ) := v ⬝ᵥ Q.J *ᵥ v = 0

theorem quadratic (a c d : ℂ) (hd : d ≠ 0) : ∃ t : ℂ, a + t * c + t^2 * d = 0 := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (c^2 - 4*a*d) (show 0 < 2 by decide)
  refine ⟨(r-c)/(2*d),?_⟩
  field_simp
  linear_combination hr

theorem null_vector (Q : Form (Fin m) b) (v w : Fin m → ℂ) (h : ¬ null Q w) :
    ∃ t : ℂ, null Q (v + t • w) := by
  obtain ⟨t,ht⟩ := quadratic (v ⬝ᵥ Q.J *ᵥ v) (v ⬝ᵥ Q.J *ᵥ w + w ⬝ᵥ Q.J *ᵥ v)
    (w ⬝ᵥ Q.J *ᵥ w) h
  refine ⟨t,?_⟩
  simp only [null,mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,smul_eq_mul]
  linear_combination ht

theorem nonzero (hv : v ≠ 0) (h : star v ⬝ᵥ w = 0) (t : ℂ) : v + t • w ≠ 0 := by
  intro he
  have hz := congrArg (fun x ↦ star v ⬝ᵥ x) he
  simp only [dotProduct_add,dotProduct_smul,h,smul_zero,add_zero,dotProduct_zero] at hz
  exact norm_ne hv hz

theorem alternating (Q : Form (Fin m) true) (v : Fin m → ℂ) : null Q v := by
  have he : v ⬝ᵥ Q.J *ᵥ v = -(v ⬝ᵥ Q.J *ᵥ v) := by
    calc
      _ = (Q.Jᵀ *ᵥ v) ⬝ᵥ v := by rw [mulVec_transpose,dotProduct_mulVec]
      _ = _ := by
        rw [Q.symmetry,smul_mulVec,smul_dotProduct,dotProduct_comm (Q.J *ᵥ v)]
        simp [SiegelGenerator.sign]
  exact (mul_eq_zero.mp (show (2:ℂ)*(v ⬝ᵥ Q.J *ᵥ v) = 0 by
    rw [two_mul,← eq_neg_iff_add_eq_zero]; exact he)).resolve_left (by norm_num)

end BMSZ.Theory.SiegelEigenline
