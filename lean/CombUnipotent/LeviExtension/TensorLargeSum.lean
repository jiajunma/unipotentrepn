import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Analysis.Complex.Basic

/-! # Exhaustion on the polynomial tensor module -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open Module MvPolynomial
open scoped TensorProduct

/-- A finite tensor has a common bound for all its polynomial components. -/
theorem tensor_large_sum {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (H : ℕ → End ℂ (MvPolynomial (Fin 2) ℂ ⊗[ℂ] Z))
    (hh : ∀ n p z, H n (p ⊗ₜ[ℂ] z) = (homogeneousComponent n p) ⊗ₜ[ℂ] z)
    (hp : ∀ (p : MvPolynomial (Fin 2) ℂ) (N : ℕ), p.totalDegree < N →
      (∑ i ∈ Finset.range N, homogeneousComponent i p) = p)
    (w : MvPolynomial (Fin 2) ℂ ⊗[ℂ] Z) :
  ∃ m, ∀ N : ℕ, m ≤ N → (∑ i ∈ Finset.range N, H i w) = w := by
  induction w using TensorProduct.induction_on with
  | zero =>
    refine ⟨0, ?_⟩
    intro N h
    simp
  | tmul p z =>
    refine ⟨p.totalDegree + 1, ?_⟩
    intro N h
    simp_rw [hh]
    rw [← TensorProduct.sum_tmul, hp p N h]
  | add x y ihx ihy =>
    obtain ⟨a, ha⟩ := ihx
    obtain ⟨b, hb⟩ := ihy
    refine ⟨max a b, ?_⟩
    intro N h
    simp_rw [_root_.map_add]
    rw [Finset.sum_add_distrib, ha N (le_trans (le_max_left a b) h),
      hb N (le_trans (le_max_right a b) h)]

end BMSZ.Theory.LeviExtension.CompactLift
