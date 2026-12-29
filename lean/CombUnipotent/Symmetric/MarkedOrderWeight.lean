import CombUnipotent.Symmetric.MarkedOrderedCartan
import CombUnipotent.Symmetric.MarkedCrossWeight

/-! # All weights and the doubled differential in the abstract Cartan coordinates -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (B : Basis (Fin n) K V)

theorem diagonal_expansion (d : diagonalLie B) : ∑ i, coordinate B i d • basisAxis B i = d := by
  apply (diagonalEquiv B).injective
  rw [map_sum]
  funext j
  change _ = coordinate B j d
  rw [Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply]
  change ∑ i, coordinate B i d * coordinate B j (basisAxis B i) = _
  simp [coordinate_axis]

theorem weight_ext {w v : Dual K (diagonalLie B)}
    (h : ∀ i, w (basisAxis B i) = v (basisAxis B i)) : w = v := by
  apply LinearMap.ext
  intro d
  rw [← diagonal_expansion B d, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul, h]

theorem weight_expansion (w : Dual K (diagonalLie B)) :
    weight B (fun i ↦ w (basisAxis B i)) = w :=
  weight_ext B fun i ↦ weight_axis B _ i

/-- The coordinates of a weight are its values on the diagonal projections. -/
def weightEquiv : (Fin n → K) ≃ₗ[K] Dual K (diagonalLie B) where
  toFun := weight B
  invFun w i := w (basisAxis B i)
  left_inv w := funext (weight_axis B w)
  right_inv := weight_expansion B
  map_add' v w := weight_ext B fun i ↦ by
    rw [LinearMap.add_apply, weight_axis, weight_axis, weight_axis]
    rfl
  map_smul' c w := weight_ext B fun i ↦ by
    rw [LinearMap.smul_apply, weight_axis, weight_axis]
    rfl

theorem weightEquiv_apply (w : Fin n → K) : weightEquiv B w = weight B w := rfl

theorem weightEquiv_symm (w : Dual K (diagonalLie B)) (i : Fin n) :
    (weightEquiv B).symm w i = w (basisAxis B i) := rfl

theorem weight_coroot (w : Fin n → K) (i j : Fin n) :
    weight B w (dualRoot B i j) = w i - w j := by
  rw [dualRoot, map_sub, weight_axis, weight_axis]

theorem xi_weight_coroot (a : S n) (w : Fin n → K) (i j : Fin n) :
    xiDual B a (abstractWeight w) (dualRoot B i j) = w (a i) - w (a j) := by
  rw [xi_weight, weight_coroot]
  rfl

section Complex
variable {U : Type*} [AddCommGroup U] [Module ℂ U] (C : Basis (Fin n) ℂ U)
  {x : Marked n} {u : Bool}

theorem weight_derivative (w : Fin n → ℤ) (v : x.motions u) :
    weight C (fun i ↦ (w i : ℂ) / 2) ((diagonalEquiv C).symm v.val) = derivative w v := by
  rw [weight_apply]
  change ∑ i, (w i : ℂ) / 2 * diagonalEquiv C ((diagonalEquiv C).symm v.val) i = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem xi_derivative (a : S n) (w : Fin n → ℤ) (v : x.motions u) :
    xiDual C a (abstractWeight (fun i ↦ (w i : ℂ) / 2)) ((diagonalEquiv C).symm v.val) =
      derivative (arrange a w) v := by
  rw [xi_weight]
  exact weight_derivative C (arrange a w) v

end Complex
end BMSZ.Counting.Symmetric.Marked.Cartan
