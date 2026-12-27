import CombUnipotent.Cartans.RealParameterSubcoset

/-! # Affine restriction of the cross correction on genuine character families -/

noncomputable section

namespace BMSZ.Counting.CartanSp.Meta.Family
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open RealTorus
variable {t k : ℕ} {A L M : Type} [Fintype A] [AddCommGroup L] [AddCommGroup M]
  {m : Bool} {ξ ψ : L →+ (Axis t k A → ℤ)} {w v : Axis t k A → ℤ}
  (a : L) (j : M →+ L)

def TensorStep (γ : Family m ξ w) (δ : Family m ψ v) :=
  ∀ ν, ∃ β, v + twice (ψ ν) - (w + twice (ξ ν)) = twice β ∧
    δ.atWeight ν = γ.atWeight ν * (algebraic β).comp (project t k A)

theorem tensor_restrict (γ : Family m ξ w) (δ : Family m ψ v) :
    γ.TensorStep δ ↔ (γ.restrict a j).TensorStep (δ.restrict a j) := by
  have he (μ : M) (ζ : L →+ (Axis t k A → ℤ)) (u : Axis t k A → ℤ) :
      u + twice (ζ a) + twice ((ζ.comp j) μ) = u + twice (ζ (a + j μ)) := by
    rw [map_add, twice_add, add_assoc, AddMonoidHom.comp_apply]
  unfold TensorStep
  simp only [he]
  refine ⟨fun h μ ↦ h _, fun h ↦ ?_⟩
  apply correction_at (Z := Torus t k A) (ξ := ξ) (ψ := ψ) (w := w) (v := v)
    (γ := γ.atWeight) (δ := δ.atWeight) (a := a + j 0)
    (fun z ↦ (algebraic z).comp (project t k A)) _ γ.translated δ.translated
  · exact h 0
  · intro x y
    rw [algebraic_add, MonoidHom.mul_comp]

end BMSZ.Counting.CartanSp.Meta.Family
