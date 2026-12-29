import CombUnipotent.Analytic.MatrixDiagonalCriterion
import CombUnipotent.Analytic.ReferenceTransport
import CombUnipotent.Analytic.IntegralOrbits
import CombUnipotent.Analytic.UnitLieMap

/-! # The principal sign, the zero orbit test and conjugate diagonals -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
open scoped Matrix.Norms.Operator

theorem matrix_principal_fixed {n : ℕ} (σ : (Matrix (Fin n) (Fin n) ℂ)ˣ ≃* (Matrix (Fin n)
    (Fin n) ℂ)ˣ) :
    σ (neutralExp (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixPrincipal n)) = neutralExp (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixPrincipal n) := by
  rw [matrix_principal_unit, map_pow, matrix_central_sign_fixed σ]

theorem matrix_zero_analytic {n : ℕ} :
    AnalyticallyEven (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixPrincipal n) 0 ↔ n = 0 ∨ Odd n := by
  rw [zero_analytic, matrix_principal_unit]
  by_cases hn : n = 0
  · subst n
    constructor
    · intro _
      exact Or.inl rfl
    · intro _
      apply Units.ext
      apply Matrix.ext
      intro i j
      exact Fin.elim0 i
  · have hne : (-1 : (Matrix (Fin n) (Fin n) ℂ)ˣ) ≠ 1 := by
      intro h
      let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      have h' := congrArg (fun u : (Matrix (Fin n) (Fin n) ℂ)ˣ => u.val i i) h
      have h'' : (-1 : ℂ) = 1 := by
        simpa using h'
      exact (by norm_num : (-1 : ℂ) ≠ 1) h''
    rw [neg_one_pow_eq_one_iff_even hne, Nat.even_add_one]
    simp [hn]

theorem matrix_conjugate_integral {n : ℕ} (u : (Matrix (Fin n) (Fin n) ℂ)ˣ) (d : Fin n → ℂ) :
    AnalyticallyIntegral (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixPrincipal n) (unitAdj (Matrix (Fin n) (Fin n) ℂ) u (Matrix.diagonal d)) ↔ ∀ i, ∃ k : ℤ, d i = ((n : ℂ) - 1) / 2 + k := by
  let D := unitData (Matrix (Fin n) (Fin n) ℂ)
  have hz : neutralExp D (matrixPrincipal n) ∈
      Subgroup.center ((Matrix (Fin n) (Fin n) ℂ)ˣ) := by
    rw [matrix_principal_unit]
    exact (Subgroup.center _).pow_mem matrix_central_negative _
  have aux (x : Matrix (Fin n) (Fin n) ℂ) :
      AnalyticallyIntegral D (matrixPrincipal n) (D.adj u x) ↔
        AnalyticallyIntegral D (matrixPrincipal n) x := by
    constructor
    · intro hi
      have h := integral_conjugate D u⁻¹ hz hi
      have heq : D.adj u⁻¹ (D.adj u x) = x := by
        change (D.adj u⁻¹ * D.adj u) x = x
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl
      rw [heq] at h
      exact h
    · intro hi
      exact integral_conjugate D u hz hi
  exact (aux (Matrix.diagonal d)).trans (matrix_diagonal_integral d)

theorem matrix_conjugate_even {n : ℕ} (u : (Matrix (Fin n) (Fin n) ℂ)ˣ) (d : Fin n → ℂ) :
    AnalyticallyEven (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixPrincipal n) (unitAdj (Matrix (Fin n) (Fin n) ℂ) u (Matrix.diagonal d)) ↔ ∀ i, ∃ k : ℤ, d i - ((n : ℂ) - 1) = 2 * (k : ℂ) := by
  have hz : neutralExp (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixPrincipal n) ∈
      Subgroup.center ((Matrix (Fin n) (Fin n) ℂ)ˣ) := by
    rw [matrix_principal_unit]
    exact (Subgroup.center _).pow_mem matrix_central_negative _
  have aux (x : Matrix (Fin n) (Fin n) ℂ) :
      AnalyticallyIntegral (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixPrincipal n)
          ((unitData (Matrix (Fin n) (Fin n) ℂ)).adj u x) ↔
        AnalyticallyIntegral (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixPrincipal n) x := by
    constructor
    · intro hi
      have h := integral_conjugate (unitData (Matrix (Fin n) (Fin n) ℂ)) (u⁻¹) hz hi
      have heq :
          (unitData (Matrix (Fin n) (Fin n) ℂ)).adj (u⁻¹)
              ((unitData (Matrix (Fin n) (Fin n) ℂ)).adj u x) = x := by
        change ((unitData (Matrix (Fin n) (Fin n) ℂ)).adj (u⁻¹) *
          (unitData (Matrix (Fin n) (Fin n) ℂ)).adj u) x = x
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl
      rw [heq] at h
      exact h
    · intro hi
      exact integral_conjugate (unitData (Matrix (Fin n) (Fin n) ℂ)) u hz hi
  refine Iff.trans ?_ (matrix_diagonal_even d)
  unfold AnalyticallyEven
  change
    AnalyticallyIntegral (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixPrincipal n)
        ((2 : ℂ)⁻¹ • (unitData (Matrix (Fin n) (Fin n) ℂ)).adj u
          (Matrix.diagonal d)) ↔
      AnalyticallyIntegral (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixPrincipal n)
        ((2 : ℂ)⁻¹ • Matrix.diagonal d)
  rw [← map_smul]
  exact aux ((2 : ℂ)⁻¹ • Matrix.diagonal d)

end BMSZ.Counting.Analytic
