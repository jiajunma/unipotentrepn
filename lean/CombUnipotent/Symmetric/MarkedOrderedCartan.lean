import CombUnipotent.Symmetric.MarkedPositiveRoots

/-! # Ordered abelianization coordinates and the maps in Counting (4.1)

The order a sends a basis index to its abstract position. Thus the map
from abstract coordinates to the Cartan puts coordinate a i on line i.
-/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (B : Basis (Fin n) K V) (a : Equiv.Perm (Fin n))

def ordered : (triangular B a ⧸ derived B a) ≃ₗ[K] (Fin n → K) :=
  ((abelianization B a).trans (diagonalEquiv B)).trans (LinearEquiv.funCongrLeft K K a.symm)

theorem ordered_mk (f : triangular B a) (i : Fin n) :
    ordered B a (Submodule.Quotient.mk f) i = entry B f.val (a.symm i) (a.symm i) :=
  congrFun ((diagonalEquiv B).apply_symm_apply (readDiagonal B f.val)) (a.symm i)

def xi : (Fin n → K) ≃ₗ[K] diagonalLie B :=
  (LinearEquiv.funCongrLeft K K a).trans (diagonalEquiv B).symm

theorem xi_apply (z : Fin n → K) (i : Fin n) :
    (xi B a z).val (B i) = z (a i) • B i :=
  diagonalEquiv_symm_apply B (z ∘ a) i

theorem coordinate_xi (z : Fin n → K) (i : Fin n) :
    coordinate B i (xi B a z) = z (a i) :=
  read_eigenvalue B (xi_apply B a z i)

theorem xi_inverse (d : diagonalLie B) :
    (xi B a).symm d =
      ordered B a (Submodule.Quotient.mk (LieSubalgebra.inclusion (diagonal_le B a) d)) := by
  rw [← abelianization_symm, ordered, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  rfl

theorem xi_ordered (z : Fin n → K) :
    ordered B a (Submodule.Quotient.mk (LieSubalgebra.inclusion (diagonal_le B a)
      (xi B a z))) = z := by
  rw [← xi_inverse, LinearEquiv.symm_apply_apply]

theorem xi_injective : Function.Injective (xi B) := by
  intro a b h
  apply Equiv.ext
  intro i
  let z : Fin n → K := Pi.single (a i) 1
  have e := coordinate_xi B a z i
  rw [h, coordinate_xi] at e
  by_contra hn
  simp [z, Pi.single_apply, Ne.symm hn] at e

def xiDual : Dual K (Fin n → K) ≃ₗ[K] Dual K (diagonalLie B) := (xi B a).symm.dualMap

theorem xiDual_apply (w : Dual K (Fin n → K)) (z : Fin n → K) :
    xiDual B a w (xi B a z) = w z := by
  rw [xiDual, LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply]

theorem xi_coordinate (i : Fin n) :
    xiDual B a (LinearMap.proj (a i)) = coordinate B i := by
  apply LinearMap.ext
  intro d
  obtain ⟨z, rfl⟩ := (xi B a).surjective d
  rw [xiDual_apply, coordinate_xi]
  rfl

theorem xi_root (i j : Fin n) :
    xiDual B a ((LinearMap.proj (a i) : Dual K (Fin n → K)) - LinearMap.proj (a j)) = root B i j := by
  rw [map_sub, xi_coordinate, xi_coordinate]
  rfl

def abstractWeight (w : Fin n → K) : Dual K (Fin n → K) :=
  ∑ i, w i • LinearMap.proj i

def weight (w : Fin n → K) : Dual K (diagonalLie B) :=
  ∑ i, w i • coordinate B i

theorem weight_apply (w : Fin n → K) (d : diagonalLie B) :
    weight B w d = ∑ i, w i * coordinate B i d := by
  simp [weight, LinearMap.sum_apply]

theorem xi_weight (w : Fin n → K) :
    xiDual B a (abstractWeight w) = weight B (w ∘ a) := by
  rw [abstractWeight, ← Equiv.sum_comp a, map_sum, weight]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, xi_coordinate, Function.comp_apply]

theorem weight_axis (w : Fin n → K) (j : Fin n) : weight B w (basisAxis B j) = w j := by
  simp [weight_apply, coordinate_axis]

theorem xiDual_injective : Function.Injective (xiDual B) := by
  intro a b h
  apply xi_injective B
  apply LinearEquiv.ext
  intro z
  apply Subtype.ext
  apply B.ext
  intro i
  have he := xi_weight B a z
  rw [h, xi_weight] at he
  have he' := DFunLike.congr_fun he (basisAxis B i)
  rw [weight_axis, weight_axis] at he'
  rw [xi_apply, xi_apply, show z (b i) = z (a i) from he']

end BMSZ.Counting.Symmetric.Marked.Cartan
