import CombUnipotent.Howe.JointOrdering

/-!
# Normal order and the isotropic contraction test

Keep the half trace when moving the derivatives. The contraction
kills the entire flag polynomial if its restriction to the selected
labels is zero. No conditions on derivatives of the other variables
are imposed on the operator.
-/

noncomputable section
namespace BMSZ.Howe.JointTest
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
open Analysis.SectionTen.Moment Fock
open Complex (I)
variable {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℂ E]
  {H : ClassicalSpace E}
variable (b : Darboux H ι)

theorem normal_order [FiniteDimensional ℂ E] {Y : Module.End ℂ E} (hy : Y ∈ H.g) (p : Poly ι) :
    Quantization.quantize H (letters b) Y p =
      field (linearPart b Y) p + (2:ℂ)⁻¹ • (contract (lowerPart b Y) p -
        create (raisePart b Y) p + diagonalSum (linearPart b Y) • p) := by
  rw [quad_formula,sum_sub_distrib,first_sum,second_sum b hy]
  apply (smul_right_injective (M := Poly ι) (show (2:ℂ) ≠ 0 from two_ne_zero))
  dsimp only
  rw [smul_inv_smul₀ two_ne_zero,smul_add,smul_inv_smul₀ two_ne_zero,two_smul]
  abel

variable {l : ℕ} (z : Fin l → Fin l → ι) (u : Fin l → ℕ)

theorem contract_flag (D : ι → ι → ℂ)
    (h : ∀ i j a c, D (z i j) (z a c) = 0) : contract D (flag z u) = 0 := by
  refine sum_eq_zero fun s _ ↦ sum_eq_zero fun t _ ↦ ?_
  by_cases hs : ∃ i j, z i j = s
  · obtain ⟨i,j,rfl⟩ := hs
    by_cases ht : ∃ a c, z a c = t
    · obtain ⟨a,c,rfl⟩ := ht
      rw [h,zero_smul]
    push Not at ht
    rw [outside_flag z u t ht,map_zero,smul_zero]
  push Not at hs
  rw [pderiv_comm,outside_flag z u s hs,map_zero,smul_zero]

theorem create_transpose (C : ι → ι → ℂ) (p q : Poly ι) :
    pairing (create C p) q = pairing p (contract (fun i j ↦ conj (C i j)) q) := by
  simp only [create,contract,sum_left,sum_right,smul_left,smul_right,starRingEnd_self_apply]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm (X i),transpose,mul_comm (X j),transpose,pderiv_comm]

end BMSZ.Howe.JointTest
