import CombUnipotent.LeviExtension.OrbitChartCommutation
import CombUnipotent.Orbit.Eigenflag.CayleyConjugation
import CombUnipotent.Orbit.Eigenflag.CayleyVariation
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.MovingIncidence
import CombUnipotent.Classical.Cartan

/-! # The commutator with C.S survives conjugation by A -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V σ : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup E] [Module ℂ E] [Finite σ]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (d : E →ₗ[ℂ] End ℂ V) (N : E → End ℂ V)
    (C : ClassicalSpace V) (A L : End ℂ V)

/-- The commutator with C.S survives conjugation by A. -/
theorem orbit_chart_invariant {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (C : ClassicalSpace V) (A L : End ℂ V) (h : C.S * A = A * C.S) (hL : L ∈ C.p) : ∀ v : V, C.S (conjugated A L v) = - (conjugated A L) (C.S v) := by
  have hSA : ∀ x : V, C.S (A x) = A (C.S x) := by
    intro x
    simpa using congrArg (fun f : End ℂ V => f x) h
  have hL2 : ∀ x : V, C.S (L x) = -L (C.S x) := hL.2
  have hconj : ∀ x : V, conjugated A L x = A (L (Ring.inverse A x)) := by
    intro x
    simp [conjugated]
  by_cases hA : IsUnit A
  · have hAA : ∀ x : V, A (Ring.inverse A x) = x := by
      intro x
      simpa using congrArg (fun f : End ℂ V => f x) (Ring.mul_inverse_cancel A hA)
    have hIA : ∀ x : V, Ring.inverse A (A x) = x := by
      intro x
      simpa using congrArg (fun f : End ℂ V => f x) (Ring.inverse_mul_cancel A hA)
    have hIR : ∀ x : V, C.S (Ring.inverse A x) = Ring.inverse A (C.S x) := by
      intro x
      have hx := hSA (Ring.inverse A x)
      rw [hAA x] at hx
      have hx' := congrArg (fun y : V => Ring.inverse A y) hx
      rw [hIA] at hx'
      exact hx'.symm
    intro v
    rw [hconj v, hconj (C.S v), hSA (L (Ring.inverse A v)),
      hL2 (Ring.inverse A v), map_neg, hIR v]
  · intro v
    have hI0 : Ring.inverse A = (0 : End ℂ V) := Ring.inverse_non_unit A hA
    rw [hconj v, hconj (C.S v), hI0]
    simp

end BMSZ.Theory.LeviExtension.Effective
