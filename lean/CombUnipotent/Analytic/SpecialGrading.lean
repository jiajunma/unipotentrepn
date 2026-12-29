import CombUnipotent.Analytic.SpecialReference
import CombUnipotent.Analytic.MatrixGradingChain

/-! # Roots and the standard triple on the trace kernel -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap LieModule Filter Topology
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] BMSZ.Counting.Analytic.restrictedComplexLie

theorem special_string_triple (n : ℕ) :
    Triple (specialPrincipal n) (specialRaising n) (specialLowering n) := by
  apply (special_triple_iff _ _ _).mpr
  exact matrix_string_triple n

theorem special_standard_weight {n : ℕ} (i j : Fin n) (hij : i ≠ j) (z : ℂ) :
    ⁅specialPrincipal n, LieAlgebra.SpecialLinear.single i j hij z⁆ = (2 * ((j.val : ℂ) -
      i.val)) • LieAlgebra.SpecialLinear.single i j hij z := by
  apply Subtype.ext
  change ⁅Matrix.diagonal (standardDiagonal n), Matrix.single i j z⁆ =
    (2 * ((j.val : ℂ) - i.val)) • Matrix.single i j z
  rw [matrix_single_weight, matrix_standard_weight]

theorem special_standard_diagonal {n : ℕ} (i j : Fin n) (z : ℂ) :
    ⁅specialPrincipal n, LieAlgebra.SpecialLinear.singleSubSingle i j z⁆ = 0 := by
  apply Subtype.ext
  change ⁅Matrix.diagonal (standardDiagonal n), Matrix.single i i z - Matrix.single j j z⁆ = 0
  rw [lie_sub, matrix_single_weight, matrix_single_weight]
  simp

theorem special_standard_fix {n : ℕ} (x : SpecialLie (Fin n)) :
    x ∈ lieFix (specialPrincipal n) ↔ ∃ d : Fin n → ℂ, specialIncl x = Matrix.diagonal d ∧ ∑ i,
      d i = 0 := by
  rw [← special_incl_lieFix (specialPrincipal n)]
  change specialIncl x ∈
    LinearMap.ker (toEnd ℂ (Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ)
      (matrixPrincipal n)) ↔ _
  rw [matrix_standard_kernel]
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨d, hd, ?_⟩
    have htrace := special_incl_trace x
    rw [hd, Matrix.trace_diagonal] at htrace
    exact htrace
  · rintro ⟨d, hd, hsum⟩
    exact ⟨d, hd⟩

theorem special_standard_bound {n : ℕ} {x : SpecialLie (Fin n)} (hx : x ≠ 0) {z : ℂ} (hw :
    ⁅specialPrincipal n, x⁆ = z • x) :
    ∃ k : ℤ, z = 2 * (k : ℂ) ∧ -(n : ℤ) < k ∧ k < n := by
  have hx' : specialIncl x ≠ 0 := by
    intro h
    apply hx
    apply special_incl_injective
    simpa using h
  exact matrix_standard_weight_bound hx'
    ((special_incl_weight_iff (specialPrincipal n) x z).mpr hw)

theorem special_raising_profile (n k : ℕ) :
    matrixPowerRank (specialIncl (specialRaising n)) k = n - k := by
  exact matrix_string_ranks n k

theorem special_split_adjacent {n : ℕ} (i j : Fin n) (hij : j.val = i.val + 1) (z : ℂ) :
    ∃ x : SpecialLie (Fin n), specialIncl x = Matrix.single i j z ∧ ⁅specialPrincipal n, x⁆ = (2
      : ℂ) • x := by
  have h : i ≠ j := by
    intro h'
    subst j
    omega
  refine ⟨LieAlgebra.SpecialLinear.single i j h z, rfl, ?_⟩
  apply Subtype.ext
  change ⁅Matrix.diagonal (standardDiagonal n), Matrix.single i j z⁆ =
    (2 : ℂ) • Matrix.single i j z
  rw [matrix_single_weight, matrix_standard_weight]
  have hc : (2 : ℂ) * ((j.val : ℂ) - (i.val : ℂ)) = 2 := by
    rw [hij]
    push_cast
    ring
  rw [hc]

theorem special_string_extreme_kernel (n : ℕ) :
    finrank ℂ (ker (Matrix.toLin' (specialIncl (specialRaising n)))) = min n 1 := by exact matrix_string_kernel n

theorem special_horizontal_roots {n : ℕ} (x : SpecialLie (Fin n)) (z : ℂ) :
    ⁅specialPrincipal n, x⁆ = z • x ↔ ∀ i j, specialIncl x i j ≠ 0 → 2 * ((j.val : ℂ) - i.val) =
      z := by
  rw [← special_incl_weight_iff]
  change ⁅Matrix.diagonal (standardDiagonal n), specialIncl x⁆ = z • specialIncl x ↔ _
  simp only [matrix_weight_support, matrix_standard_weight]

end BMSZ.Counting.Analytic
