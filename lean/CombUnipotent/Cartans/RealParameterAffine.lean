import CombUnipotent.Cartans.RealParameterRestriction

/-! # Compatibility of lattice restriction with conjugation and the cross correction -/

noncomputable section

namespace BMSZ.Counting.RealTorus
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Lines

variable {t s r t' s' r' : ℕ} {A B L M : Type} [AddCommGroup L] [AddMonoid M]
  {ξ ψ : L →+ (Axes t s r A → ℤ)} {w v : Axes t s r A → ℤ}
  {κ : L →+ (Axes t' s' r' B → ℤ)} {d : Axes t' s' r' B → ℤ}
  (a : L) (j : M →+ L)

theorem displacement_add (β : Axes t s r A → ℤ) (ν : M) :
    displacement (ξ.comp j) (ψ.comp j) (displacement ξ ψ β a) ν =
      displacement ξ ψ β (a + j ν) := by
  simp only [displacement, AddMonoidHom.comp_apply, map_add]
  abel

theorem shifted_twice (β : Axes t s r A → ℤ) (h : v = w + twice β) :
    v + twice (ψ a) = w + twice (ξ a) + twice (displacement ξ ψ β a) := by
  rw [displacement, sub_eq_add_neg, twice_add, twice_add, twice_neg, h]
  abel

namespace Gamma

variable [Fintype A] [Fintype B] (γ : Gamma ξ w)

theorem transport_restrict (δ : Gamma κ d)
    (f : Diagonal t s r A →* Diagonal t' s' r' B)
    (hf : ∀ ν, (algebraic (κ ν)).comp f = algebraic (ξ ν)) :
    (∀ ν, γ.atWeight ν = (δ.atWeight ν).comp f) ↔
      ∀ μ, (γ.restrict a j).atWeight μ = ((δ.restrict a j).atWeight μ).comp f := by
  refine ⟨fun h μ ↦ h (a + j μ), ?_⟩
  intro h ν
  have he := h 0
  rw [restrict_zero, restrict_zero] at he
  conv_lhs => rw [← add_sub_cancel a ν]
  conv_rhs => rw [← add_sub_cancel a ν]
  rw [γ.translated, δ.translated, he, MonoidHom.mul_comp, hf]

theorem transport_at (δ : Gamma κ d) (x : Diagonal t s r A) (y : Diagonal t' s' r' B)
    (hf : ∀ ν, algebraic (κ ν) y = algebraic (ξ ν) x) :
    (∀ ν, γ.atWeight ν x = δ.atWeight ν y) ↔
      ∀ μ, (γ.restrict a j).atWeight μ x = (δ.restrict a j).atWeight μ y := by
  refine ⟨fun h μ ↦ h (a + j μ), ?_⟩
  intro h ν
  have he := h 0
  rw [restrict_zero, restrict_zero] at he
  rw [← add_sub_cancel a ν, γ.translated, δ.translated, MonoidHom.mul_apply,
    MonoidHom.mul_apply, he, hf]

theorem cross_restrict (δ : Gamma ψ v) (β : Axes t s r A → ℤ) :
    (∀ ν, δ.atWeight ν = γ.atWeight ν * algebraic (displacement ξ ψ β ν)) ↔
      ∀ μ, (δ.restrict a j).atWeight μ =
        (γ.restrict a j).atWeight μ *
          algebraic (displacement (ξ.comp j) (ψ.comp j) (displacement ξ ψ β a) μ) := by
  constructor
  · intro h μ
    rw [displacement_add]
    exact h _
  · intro h ν
    have he := h 0
    rw [displacement_add, map_zero, add_zero, restrict_zero, restrict_zero] at he
    rw [← add_sub_cancel a ν, δ.translated, γ.translated, he, mul_assoc, mul_assoc,
      ← algebraic_add, ← algebraic_add]
    congr 2
    simp only [displacement, map_add]
    abel

end Gamma

end BMSZ.Counting.RealTorus
