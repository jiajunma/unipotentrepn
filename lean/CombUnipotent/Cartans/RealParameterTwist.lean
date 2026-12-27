import CombUnipotent.Cartans.RealParameterFamily

/-! # Tensor translation of the full family from the base character -/

noncomputable section

namespace BMSZ.Counting.RealTorus
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum Lines
variable {t s r : ℕ} {A L : Type} [AddMonoid L]
  {ξ ψ : L →+ (Axes t s r A → ℤ)} {w v : Axes t s r A → ℤ}

/-- A correction at one weight determines the correction at every
weight of the lattice coset. -/
def displacement (ξ ψ : L →+ (Axes t s r A → ℤ)) (β : Axes t s r A → ℤ) (ν : L) :=
  β + ψ ν - ξ ν

theorem displacement_eq {β : Axes t s r A → ℤ} (h : v = w + twice β) (ν : L) :
    (v + twice (ψ ν)) - (w + twice (ξ ν)) = twice (displacement ξ ψ β ν) := by
  funext i
  simp only [h,Pi.sub_apply,Pi.add_apply,twice,displacement]
  ring

namespace Gamma
variable [Fintype A]

theorem twist (γ : Gamma ξ w) (δ : Gamma ψ v)
    (β : Axes t s r A → ℤ) (h : v = w + twice β)
    (hs : ∀ x, δ.split x = γ.split x * ∏ a, ((x a).val : ℂ) ^ β (inr (inr a))) (ν : L) :
    δ.atWeight ν = γ.atWeight ν * algebraic (displacement ξ ψ β ν) := by
  have he : δ.atWeight 0 = γ.atWeight 0 * algebraic β := by
    refine δ.base_diff.unique (by rw [h]; exact γ.base_diff.translate β) ?_
    apply MonoidHom.ext
    intro x
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,MonoidHom.mul_apply,algebraic_signs]
    exact hs x
  rw [δ.translate_base ν,he,γ.translate_base ν,displacement,mul_assoc,mul_assoc,
    ← algebraic_add,← algebraic_add,add_comm (ξ ν),sub_add_cancel]

end Gamma

end BMSZ.Counting.RealTorus
