import CombUnipotent.Homogeneous.PairEvaluation
import Mathlib.RingTheory.FiniteStability

/-! # Specializing a matrix identity with all scalar relations intact -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {A B K L : Type*} [CommRing A] [CommRing B] [Field K] [Field L]
variable {C R : Type*} [CommRing C] [CommRing R] [Algebra K A] [Algebra K B]
  [Algebra K C] [Algebra K R] [Algebra K L]
variable {ι μ : Type*} [Algebra.FiniteType K R] [IsAlgClosed K]

/-- A test for equality that keeps every relation at the original point.
The source may have nilpotents. -/
theorem scalar_transfer (φ : R →ₐ[K] L) (a b : R)
    (h : ∀ ψ : R →ₐ[K] K, (∀ c d, φ c = φ d → ψ c = ψ d) → ψ a = ψ b) :
    φ a = φ b := by
  by_contra hn
  obtain ⟨ψ,hψ,hz⟩ := specialize φ (a := a - b) (by rw [map_sub]; exact sub_ne_zero.mpr hn)
  have he := h ψ (fun c d hcd ↦ by
    have := hz (c - d) (by rw [map_sub,hcd,sub_self])
    rwa [map_sub,sub_eq_zero] at this)
  exact hψ (by rw [map_sub,he,sub_self])

theorem matrix_transfer (φ : R →ₐ[K] L) (M N : Matrix ι μ R)
    (h : ∀ ψ : R →ₐ[K] K, (∀ c d, φ c = φ d → ψ c = ψ d) → M.map ψ = N.map ψ) :
    M.map φ = N.map φ := by
  ext i j
  exact scalar_transfer φ (M i j) (N i j)
    (fun ψ hp ↦ congrArg (fun P : Matrix ι μ K ↦ P i j) (h ψ hp))

omit [IsAlgClosed K] in
theorem finite_pair [Algebra.FiniteType K B] [Algebra.FiniteType K C] :
    Algebra.FiniteType K (B ⊗[K] C) :=
  Algebra.FiniteType.trans (S := B) inferInstance inferInstance

/-- Polynomial functions of a pair of lifts can be specialized with
their common base point. -/
theorem pair_transfer (π : A →ₐ[K] B) [Algebra.FiniteType K B] (x y : B →ₐ[K] L)
    (he : ∀ a, x (π a) = y (π a)) (s t : B ⊗[K] B)
    (h : ∀ u v : B →ₐ[K] K, (∀ a, u (π a) = v (π a)) →
      pairEval u v s = pairEval u v t) :
    pairEval x y s = pairEval x y t := by
  have : Algebra.FiniteType K (B ⊗[K] B) := finite_pair
  apply scalar_transfer (pairEval x y)
  intro ψ hψ
  have hl := h (ψ.comp Algebra.TensorProduct.includeLeft)
    (ψ.comp Algebra.TensorProduct.includeRight) (fun a ↦ hψ _ _ (by
      simp [Algebra.TensorProduct.includeLeft_apply,Algebra.TensorProduct.includeRight_apply,
        pair_tmul,he]))
  rwa [pair_unique] at hl

end BMSZ.Homogeneous
