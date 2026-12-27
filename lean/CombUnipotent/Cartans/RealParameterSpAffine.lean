import CombUnipotent.Cartans.RealParameterSpRestriction

/-! # Affine restriction and transport on the twofold cover -/

noncomputable section

namespace BMSZ.Counting.CartanSp.Meta.Family
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open RealTorus
variable {t k t' k' : ℕ} {A B L M : Type} [Fintype A] [Fintype B]
  [AddCommGroup L] [AddMonoid M] {m : Bool}
  {ξ ψ : L →+ (Axis t k A → ℤ)} {w v : Axis t k A → ℤ}
  {κ : L →+ (Axis t' k' B → ℤ)} {d : Axis t' k' B → ℤ}
  (a : L) (j : M →+ L) (γ : Family m ξ w)

theorem transport_restrict (δ : Family m κ d)
    (f : Torus t k A →* Torus t' k' B)
    (hf : ∀ ν, ((algebraic (κ ν)).comp (project t' k' B)).comp f =
      (algebraic (ξ ν)).comp (project t k A)) :
    (∀ ν, γ.atWeight ν = (δ.atWeight ν).comp f) ↔
      ∀ μ, (γ.restrict a j).atWeight μ = ((δ.restrict a j).atWeight μ).comp f := by
  refine ⟨fun h μ ↦ h (a + j μ), ?_⟩
  intro h ν
  have he := h 0
  rw [restrict_zero, restrict_zero] at he
  rw [← add_sub_cancel a ν, γ.translated, δ.translated, he, MonoidHom.mul_comp, hf]

theorem transport_at (δ : Family m κ d) (x : Torus t k A) (y : Torus t' k' B)
    (hf : ∀ ν, algebraic (κ ν) (project _ _ _ y) = algebraic (ξ ν) (project _ _ _ x)) :
    (∀ ν, γ.atWeight ν x = δ.atWeight ν y) ↔
      ∀ μ, (γ.restrict a j).atWeight μ x = (δ.restrict a j).atWeight μ y := by
  refine ⟨fun h μ ↦ h (a + j μ), ?_⟩
  intro h ν
  have he := h 0
  rw [restrict_zero, restrict_zero] at he
  rw [← add_sub_cancel a ν, γ.translated, δ.translated, MonoidHom.mul_apply,
    MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, he, hf]

theorem cross_restrict (δ : Family m ψ v) (β : Axis t k A → ℤ) :
    (∀ ν, δ.atWeight ν =
      γ.atWeight ν * (algebraic (displacement ξ ψ β ν)).comp (project t k A)) ↔
      ∀ μ, (δ.restrict a j).atWeight μ =
        (γ.restrict a j).atWeight μ * (algebraic
          (displacement (ξ.comp j) (ψ.comp j) (displacement ξ ψ β a) μ)).comp (project t k A) := by
  constructor
  · intro h μ
    rw [displacement_add]
    exact h _
  · intro h ν
    have he := h 0
    rw [displacement_add, map_zero, add_zero, restrict_zero, restrict_zero] at he
    rw [← add_sub_cancel a ν, δ.translated, γ.translated, he, mul_assoc, mul_assoc,
      ← MonoidHom.mul_comp, ← MonoidHom.mul_comp, ← algebraic_add, ← algebraic_add]
    have h : displacement ξ ψ β a + ψ (ν-a) = ξ (ν-a) + displacement ξ ψ β (a+(ν-a)) := by
      simp only [displacement, map_add]
      abel
    rw [h]

end BMSZ.Counting.CartanSp.Meta.Family
