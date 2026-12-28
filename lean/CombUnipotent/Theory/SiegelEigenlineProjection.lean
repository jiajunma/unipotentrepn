import CombUnipotent.Theory.SiegelEigenlineUnitary

/-! # Rank-one Hermitian projection without a square-root normalization -/

noncomputable section

namespace BMSZ.Theory.SiegelEigenline
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet Matrix
open SiegelInfinitesimal SiegelPropagation

variable {m : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {X Y P : Mat m} {v w : Fin m → ℂ} {z : ℂ}

def projector (v : Fin m → ℂ) : Mat m := (star v ⬝ᵥ v)⁻¹ • vecMulVec v (star v)

theorem self (v : Fin m → ℂ) : (projector v)ᴴ = projector v := by
  rw [projector,conjTranspose_smul,conjTranspose_vecMulVec,star_star,star_inv₀,
    ← Matrix.star_dotProduct v v]

theorem square (v : Fin m → ℂ) : projector v * projector v = projector v := by
  rw [projector,smul_mul_assoc,mul_smul_comm,vecMulVec_mul_vecMulVec,vecMulVec_smul,
    smul_smul,smul_smul]
  congr 1
  by_cases h : v = 0
  · simp [h]
  rw [mul_assoc,inv_mul_cancel₀ (norm_ne h),mul_one]

theorem apply (v w : Fin m → ℂ) : projector v *ᵥ w =
    ((star v ⬝ᵥ v)⁻¹ * (star v ⬝ᵥ w)) • v := by
  rw [projector,smul_mulVec,vecMulVec_mulVec,← smul_smul]
  ext i
  change _ * (v i * (star v ⬝ᵥ w)) = _ * ((star v ⬝ᵥ w) * v i)
  rw [mul_comm (v i)]

theorem fixes (hv : v ≠ 0) : projector v *ᵥ v = v := by
  rw [apply,inv_mul_cancel₀ (norm_ne hv),one_smul]

theorem kills (h : star v ⬝ᵥ w = 0) : projector v *ᵥ w = 0 := by
  rw [apply,h,mul_zero,zero_smul]

theorem eigen (he : Y *ᵥ v = z • v) : Y * projector v = z • projector v := by
  rw [projector,mul_smul_comm,mul_vecMulVec,he,smul_vecMulVec,smul_comm z]

theorem rank_one_det (v w : Fin m → ℂ) : (1 + vecMulVec w (star v)).det = 1 + star v ⬝ᵥ w := by
  have hm : vecMulVec w (star v) = replicateCol Unit w * replicateRow Unit (star v) := by
    ext i j
    rw [Matrix.mul_apply,Fintype.sum_unique]
    rfl
  rw [hm,det_one_add_replicateCol_mul_replicateRow]

theorem det (hv : v ≠ 0) (c : ℂ) : (1 + c • projector v).det = 1+c := by
  rw [projector,smul_smul,← smul_vecMulVec,rank_one_det,dotProduct_smul,smul_eq_mul,
    mul_assoc,inv_mul_cancel₀ (norm_ne hv),mul_one]

end BMSZ.Theory.SiegelEigenline
