import CombUnipotent.Orbit.Eigenflag.CayleyConjugation
import CombUnipotent.Orbit.Eigenflag.CayleyVariation
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.MovingIncidence
import CombUnipotent.Classical.Cartan

/-! # Membership in C.k gives commutation with C.S -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V σ : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup E] [Module ℂ E] [Finite σ]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (d : E →ₗ[ℂ] End ℂ V) (N : E → End ℂ V)
    (C : ClassicalSpace V) (A L : End ℂ V)

/-- Membership in C.k gives commutation with C.S. -/
theorem orbit_chart_operator {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (C : ClassicalSpace V) (A : End ℂ V) (hA : A ∈ C.k) : C.S * A = A * C.S := by
  have hθ : C.theta A = A := (C.mem_k.mp hA).2
  apply LinearMap.ext
  intro x
  change C.S (A x) = A (C.S x)
  have h := congrArg (fun f : End ℂ V => f (C.S x)) hθ
  rw [C.theta_apply] at h
  rw [C.S_sq x] at h
  exact h

end BMSZ.Theory.LeviExtension.Effective
