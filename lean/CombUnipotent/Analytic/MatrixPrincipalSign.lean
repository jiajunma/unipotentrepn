import CombUnipotent.Analytic.MatrixDiagonalAction
import CombUnipotent.Analytic.DiagonalLieWeights
import CombUnipotent.Analytic.StandardDiagonalPeriods

/-! # The principal sign and abstract automorphisms -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
open scoped Matrix.Norms.Operator

theorem matrix_principal_value {n : ℕ} :
    (↑(unitExp ((π * Complex.I : ℂ) • matrixPrincipal n)) : Matrix (Fin n) (Fin n) ℂ) = Matrix.scalar (Fin n) ((-1 : ℂ) ^ (n+1)) := by
  unfold matrixPrincipal
  rw [matrix_diagonal_exponential]
  exact (congrArg Matrix.diagonal (funext fun i =>
    (matrix_standard_phase i).trans (matrix_length_sign n))).trans rfl

theorem matrix_central_sign_fixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : (Matrix ι ι ℂ)ˣ ≃* (Matrix ι ι ℂ)ˣ) :
    σ (-1) = -1 := by
  have hpow : (-1 : (Matrix ι ι ℂ)ˣ) ^ 2 = 1 := by
    apply Units.ext
    simp [pow_two]
  have hcent : σ (-1) ∈ Subgroup.center ((Matrix ι ι ℂ)ˣ) := by
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨x, rfl⟩ := σ.surjective g
    have hx' := (Subgroup.mem_center_iff.mp
      (matrix_central_negative (ι := ι))) x
    have hcomm : x * (-1 : (Matrix ι ι ℂ)ˣ) = (-1) * x := by
      first
      | exact hx'
      | exact hx'.symm
    first
    | simpa only [map_mul] using congrArg σ hcomm
    | simpa only [map_mul] using congrArg σ hcomm.symm
  have hu : σ (-1) ^ 2 = 1 := by
    have h := congrArg σ hpow
    simpa only [map_pow, map_one] using h
  rcases matrix_central_involution hcent hu with h | h
  · have hEq : (-1 : (Matrix ι ι ℂ)ˣ) = 1 := by
      apply σ.injective
      calc
        σ (-1) = 1 := h
        _ = σ 1 := (map_one σ).symm
    calc
      σ (-1) = σ (1 : (Matrix ι ι ℂ)ˣ) := congrArg σ hEq
      _ = 1 := map_one σ
      _ = -1 := hEq.symm
  · exact h

end BMSZ.Counting.Analytic
