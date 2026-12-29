import CombUnipotent.CountingProof.DualModels
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Pairing the eigenspaces of a skew operator

For a diagonalizable skew operator the form pairs each weight
space perfectly with the opposite weight space. This includes
the restriction to the weight-zero subspace.
-/

namespace BMSZ.Counting.DualGroup

open Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Eigenvectors of a skew-adjoint map pair trivially unless their weights sum to zero. -/
theorem skew_pairing (B : LinearMap.BilinForm ℂ V) (H : Module.End ℂ V)
    (hs : B.IsSkewAdjoint H) {a b : ℂ} {x y : V}
    (hx : H x = a • x) (hy : H y = b • y) (hne : b ≠ -a) : B x y = 0 := by
  have h : B (H x) y = B x (-(H y)) := hs x y
  rw [hx, hy, map_smul, LinearMap.smul_apply, map_neg, map_smul,
    smul_eq_mul, smul_eq_mul] at h
  by_contra hxy
  have hab : a = -b := by
    apply mul_right_cancel₀ hxy
    rw [neg_mul]
    exact h
  apply hne
  rw [hab, neg_neg]

/-- A nondegenerate form pairs opposite weight spaces nondegenerately on both sides. -/
theorem opposite_perfect {ι : Type*} (B : LinearMap.BilinForm ℂ V) (H : Module.End ℂ V)
    (hs : B.IsSkewAdjoint H) (hn : B.Nondegenerate)
    (v : Basis ι ℂ V) (w : ι → ℂ) (hv : ∀ i, H (v i) = w i • v i) (a : ℂ) :
    (∀ x, H x = a • x → (∀ y, H y = (-a) • y → B x y = 0) → x = 0) ∧
    (∀ y, H y = (-a) • y → (∀ x, H x = a • x → B x y = 0) → y = 0) := by
  constructor
  · intro x hx h
    have hzero : B x = 0 := by
      apply v.ext
      intro i
      change B x (v i) = 0
      by_cases hi : w i = -a
      · exact h (v i) (by rw [hv i, hi])
      · exact skew_pairing B H hs hx (hv i) hi
    apply hn.1 x
    intro y
    exact LinearMap.congr_fun hzero y
  · intro y hy h
    have hzero : B.flip y = 0 := by
      apply v.ext
      intro i
      change B (v i) y = 0
      by_cases hi : w i = a
      · exact h (v i) (by rw [hv i, hi])
      · apply skew_pairing B H hs (hv i) hy
        intro he
        exact hi (neg_injective he).symm
    apply hn.2 y
    intro x
    exact LinearMap.congr_fun hzero x

end BMSZ.Counting.DualGroup
