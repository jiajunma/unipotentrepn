import CombUnipotent.Cartans.RealParameterSpAffine

/-! # The tensor correction on a whole coset is determined by a single value -/

noncomputable section

namespace BMSZ.Counting.RealTorus
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Lines
variable {t s r : ℕ} {A L M : Type} [AddCommGroup L] [AddCommGroup M]
  {ξ ψ : L →+ (Axes t s r A → ℤ)} {w v : Axes t s r A → ℤ}

theorem correction_at {Z : Type} [Monoid Z]
    (alg : (Axes t s r A → ℤ) → (Z →* ℂ))
    (ha : ∀ n m, alg (n+m) = alg n * alg m) {γ δ : L → (Z →* ℂ)}
    (hγ : ∀ a b, γ (a+b) = γ a * alg (ξ b))
    (hδ : ∀ a b, δ (a+b) = δ a * alg (ψ b)) {a : L}
    (h : ∃ β, v + twice (ψ a) - (w + twice (ξ a)) = twice β ∧ δ a = γ a * alg β)
    (ν : L) : ∃ β, v + twice (ψ ν) - (w + twice (ξ ν)) = twice β ∧
      δ ν = γ ν * alg β := by
  obtain ⟨β,hb,he⟩ := h
  let μ := ν - a
  have hμ : a + μ = ν := add_sub_cancel _ _
  refine ⟨displacement ξ ψ β μ, ?_, ?_⟩
  · rw [← hμ, map_add, map_add, twice_add, twice_add, ← add_assoc, ← add_assoc w]
    exact displacement_eq (eq_add_of_sub_eq' hb) μ
  · rw [← hμ, hγ, hδ, he, mul_assoc, mul_assoc, ← ha, ← ha, displacement,
      add_comm (ξ μ), sub_add_cancel]

variable (a : L) (j : M →+ L) [Fintype A]

namespace Gamma

def TensorStep (γ : Gamma ξ w) (δ : Gamma ψ v) :=
  ∀ ν, ∃ β, v + twice (ψ ν) - (w + twice (ξ ν)) = twice β ∧
    δ.atWeight ν = γ.atWeight ν * algebraic β

theorem tensor_restrict (γ : Gamma ξ w) (δ : Gamma ψ v) :
    γ.TensorStep δ ↔ (γ.restrict a j).TensorStep (δ.restrict a j) := by
  have he (μ : M) (ζ : L →+ (Axes t s r A → ℤ)) (u : Axes t s r A → ℤ) :
      u + twice (ζ a) + twice ((ζ.comp j) μ) = u + twice (ζ (a + j μ)) := by
    rw [map_add, twice_add, add_assoc, AddMonoidHom.comp_apply]
  unfold TensorStep
  simp only [he]
  refine ⟨fun h μ ↦ h _, fun h ↦ ?_⟩
  apply correction_at (Z := Diagonal t s r A) (ξ := ξ) (ψ := ψ) (w := w) (v := v)
    (γ := γ.atWeight) (δ := δ.atWeight) (a := a + j 0)
    algebraic algebraic_add γ.translated δ.translated
  exact h 0

end Gamma

end BMSZ.Counting.RealTorus
