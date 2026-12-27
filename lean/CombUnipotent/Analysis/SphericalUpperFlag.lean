import CombUnipotent.Analysis.SphericalUpperChain

/-!
# Pointwise estimates on the open cell

The principal nilradical minor of a negative unipotent is unit triangular.
Its absolute determinant stays one after multiplication by a compact
normalizer of the nilradical. This structural fact suffices for the
pointwise estimate. A second estimate follows by applying the lower
Cartan bound to the inverse cocycle.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open RootDensity Real Matrix MeasureTheory Finset

namespace VolumeFrame
variable {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m]

theorem projected (U V : Matrix ι m ℝ) (hu : Uᵀ * U = 1) (hv : |(Uᵀ*V).det| = 1) :
    energy U ≤ energy V := by
  have he : |∑ p : m → ι, minor U p * minor V p| = energy U := by
    rw [binet, gram, hu, det_one, mul_one, abs_mul, hv, mul_one, abs_of_nonneg (by positivity)]
  have h := sum_mul_sq_le_sq_mul_sq univ (minor U) (minor V)
  rw [← sq_abs, he, sq] at h
  exact le_of_mul_le_mul_left h (ortho U hu)

end VolumeFrame

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B K : Subgroup G} [LocallyCompactSpace B]
  {R : Signature} {a : Coord R.rank → G} (D : ANCoordinates B K)
  {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]

namespace Adjoint
variable (A : Adjoint B K R a ι m)

/-- The projected volume condition on the open-cell representatives. -/
def flag (x : G) : Prop := |(A.frameᵀ * (A.rep x⁻¹ * A.frame)).det| = 1

theorem weight_le_one (x : G) (hx : A.flag x) : D.weight x ≤ 1 := by
  have h := VolumeFrame.projected _ _ A.unit hx
  rw [A.energy_left D] at h
  have hu := VolumeFrame.ortho _ A.unit
  have he : 1 ≤ |(A.block (D.β x)⁻¹).det|^2 :=
    le_of_mul_le_mul_right (by rw [one_mul]; exact h) hu
  have hd : (1 : ℝ) ≤ |(A.block (D.β x)⁻¹).det| :=
    (sq_le_sq₀ zero_le_one (abs_nonneg _)).mp (by rw [one_pow]; exact he)
  have hw := mul_le_mul_of_nonneg_right hd (sq_nonneg (D.weight x))
  rw [one_mul, A.reciprocal D] at hw
  exact (sq_le_sq₀ (D.weight_pos _).le zero_le_one).mp (by rw [one_pow]; exact hw)

/-- The positive weights on the invariant nilradical block. -/
structure PositiveRoots (A : Adjoint B K R a ι m) where
  mem : ∀ t, a t ∈ B
  wt : Coord R.rank → m → ℝ
  table : ∀ t (f : ℝ → ℝ), (∏ i, f (wt t i)) = R.rootProd f t
  diag : ∀ t, A.block ⟨a t, mem t⟩ = diagonal (fun i ↦ exp (wt t i))

variable {A} (P : PositiveRoots A)

include P in
theorem cartan_weight {t : Coord R.rank} (ht : t ∈ R.chamber) :
    D.weight (a t) = exp (rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t) := by
  let b : B := ⟨a t, P.mem t⟩
  have h : D.β (a t) = b := by simpa using D.read_β b 1
  apply (sq_eq_sq₀ (D.weight_pos _).le (exp_pos _).le).mp
  rw [D.weight_sq, h, ← A.modulus]
  unfold b
  rw [P.diag, det_diagonal, P.table t exp, R.exp_product, R.sum_eq t ht, abs_of_pos (exp_pos _),
    sq, ← exp_add, two_mul]

theorem left_scale (b : B) (x : G) :
    D.weight (b*x) = D.weight b * D.weight x := by
  have h : D.κ (b : G) = 1 := by simpa using D.read_κ b 1
  rw [D.weight_mul, h, Subgroup.coe_one, one_mul]

theorem reciprocal_K (x : G) (k : K) :
    D.weight x * D.weight ((D.κ x : G) * (x⁻¹ * k)) = 1 := by
  rw [← D.weight_mul, mul_inv_cancel_left, D.weight_K]

include A in
theorem inverse_weight (k : K) {t : Coord R.rank} (ht : t ∈ R.chamber) :
    D.weight (k * (a t)⁻¹) ≤ exp (rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t) := by
  have h := A.weight_lower D (D.κ (k * (a t)⁻¹)) ht
  have hw := mul_le_mul_of_nonneg_left h (D.weight_pos (k * (a t)⁻¹)).le
  have he : D.weight (k * (a t)⁻¹) *
      D.weight ((D.κ (k * (a t)⁻¹) : G) * a t) = 1 := by
    rw [← D.weight_mul, inv_mul_cancel_right, D.weight_K]
  rw [he, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul] at hw
  exact hw

include P in
theorem cell_weight {t : Coord R.rank} (ht : t ∈ R.chamber)
    (x : G) (hx : A.flag (a t * x * (a t)⁻¹)) :
    D.weight x * D.weight ((D.κ x : G) * (a t)⁻¹) ≤
      exp (-rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t) := by
  have h := A.weight_le_one D _ hx
  have he : D.weight (a t * (x * (a t)⁻¹)) =
      D.weight (a t) * D.weight (x * (a t)⁻¹) :=
    left_scale D ⟨a t, P.mem t⟩ _
  rw [mul_assoc, he, cartan_weight D P ht] at h
  rw [← D.weight_mul, exp_neg, ← one_div (exp _), le_div_iff₀ (exp_pos _), mul_comm]
  exact h

end Adjoint
end BMSZ.Analysis.Positive
