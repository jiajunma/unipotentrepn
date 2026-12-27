import CombUnipotent.Analysis.SphericalVectorIwasawa
import CombUnipotent.Analysis.RootDensity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Exterior volumes from ordered minors

A real matrix indexed by a finite set of rows and a finite set of columns
represents an ordered frame. We prove Cauchy–Binet by summing over all maps
of columns into rows. Repeated rows contribute zero. This keeps the statement
valid in dimension zero, without dividing by the order of a symmetric group.
-/

noncomputable section
namespace BMSZ.Analysis.Positive.VolumeFrame
open Matrix Equiv Finset Real
open scoped Matrix

variable {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m]

def minor (U : Matrix ι m ℝ) (p : m → ι) : ℝ := (U.submatrix p id).det

theorem expand (U V : Matrix ι m ℝ) :
    (Uᵀ * V).det = ∑ p : m → ι, minor U p * ∏ i, V (p i) i := by
  classical
  simp only [det_apply', Matrix.mul_apply, transpose_apply, prod_univ_sum, mul_sum,
    Fintype.piFinset_univ, prod_mul_distrib]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro p _
  rw [minor, ← det_transpose, det_apply', sum_mul]
  simp only [transpose_apply, submatrix_apply, id_eq, mul_assoc]

omit [Fintype ι] in
theorem permute_minor (U : Matrix ι m ℝ) (p : m → ι) (σ : Perm m) :
    minor U (p ∘ σ) = (Perm.sign σ : ℤ) * minor U p :=
  Matrix.det_permute σ (U.submatrix p id)

theorem binet (U V : Matrix ι m ℝ) :
    (∑ p : m → ι, minor U p * minor V p) =
      (Fintype.card (Perm m) : ℝ) * (Uᵀ * V).det := by
  classical
  have he (p : m → ι) :
      minor V p = ∑ σ : Perm m, (Perm.sign σ : ℤ) * ∏ i, V (p (σ i)) i := by
    simp only [minor, det_apply', submatrix_apply, id_eq]
  simp_rw [he, mul_sum]
  rw [Finset.sum_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  apply sum_congr rfl
  intro σ _
  rw [expand]
  let e : (m → ι) ≃ (m → ι) := Equiv.arrowCongr σ.symm (Equiv.refl ι)
  apply Fintype.sum_equiv e
  intro p
  change _ = minor U (p ∘ σ) * ∏ i, V (p (σ i)) i
  rw [permute_minor]
  ring

/-- Squared exterior volume, with a fixed factorial normalization. -/
def energy (U : Matrix ι m ℝ) := ∑ p : m → ι, minor U p ^ 2

theorem gram (U : Matrix ι m ℝ) :
    energy U = (Fintype.card (Perm m) : ℝ) * (Uᵀ * U).det := by
  simp only [energy, sq, binet]

theorem ortho (U : Matrix ι m ℝ) (hu : Uᵀ * U = 1) : 0 < energy U := by
  rw [gram, hu, det_one, mul_one]
  exact_mod_cast Fintype.card_pos

theorem isometry [DecidableEq ι] (k : Matrix ι ι ℝ) (hk : kᵀ * k = 1)
    (U : Matrix ι m ℝ) : energy (k * U) = energy U := by
  rw [gram, gram, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Uᵀ,
    hk, Matrix.mul_one]

theorem change (U : Matrix ι m ℝ) (N : Matrix m m ℝ) :
    energy (U*N) = |N.det|^2 * energy U := by
  rw [gram, gram, transpose_mul, Matrix.mul_assoc, det_mul, ← Matrix.mul_assoc,
    det_mul, det_transpose, sq_abs]
  ring

omit [Fintype ι] in
theorem minor_repeated (U : Matrix ι m ℝ) {p : m → ι} (h : ¬ Function.Injective p) :
    minor U p = 0 := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i, j, he, hn⟩ := h
  apply Matrix.det_zero_of_row_eq hn
  ext k
  simp only [submatrix_apply, he]

variable [DecidableEq ι]

theorem diagonal_minor (w : ι → ℝ) (U : Matrix ι m ℝ) (p : m → ι) :
    minor (diagonal w * U) p = (∏ i, w (p i)) * minor U p := by
  unfold minor
  rw [← Matrix.det_mul_column (fun i ↦ w (p i))]
  congr 1
  ext i j
  simp only [submatrix_apply, diagonal_mul, of_apply]

omit [DecidableEq m] in
/-- Any selection of distinct rows contributes at most the product of
the expanding diagonal entries. -/
theorem selected_bound (w : ι → ℝ) (hp : ∀ i, 0 ≤ w i) {p : m → ι}
    (h : Function.Injective p) :
    (∏ i, w (p i)) ≤ ∏ i, max 1 (w i) := by
  classical
  calc
    _ = ∏ i ∈ univ.image p, w i := (prod_image h.injOn).symm
    _ ≤ ∏ i ∈ univ.image p, max 1 (w i) :=
      prod_le_prod₀ (fun i _ ↦ hp i) (fun i _ ↦ le_max_right _ _)
    _ ≤ _ := prod_le_prod_of_subset_of_one_le₀ (subset_univ _)
      (fun i _ ↦ (hp i).trans (le_max_right _ _)) (fun _ _ _ ↦ le_max_left _ _)

/-- Sharp Cartan bound on the squared volume of an arbitrary frame. -/
theorem diagonal_bound (w : ι → ℝ) (hp : ∀ i, 0 ≤ w i) (U : Matrix ι m ℝ) :
    energy (diagonal w * U) ≤ (∏ i, max 1 (w i))^2 * energy U := by
  simp only [energy, mul_sum, diagonal_minor, mul_pow]
  refine sum_le_sum fun p _ ↦ ?_
  by_cases h : Function.Injective p
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (prod_nonneg (fun i _ ↦ hp _)) (selected_bound w hp h) _) (sq_nonneg _)
  · simp only [minor_repeated U h, zero_pow (show 2 ≠ 0 by decide), mul_zero, le_refl]

end BMSZ.Analysis.Positive.VolumeFrame
