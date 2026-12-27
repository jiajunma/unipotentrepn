import CombUnipotent.Cartans.RealParameterAffine
import CombUnipotent.Cartans.RealParameterSpFamilies

/-! # Restriction of ordinary and genuine character families on the cover -/

noncomputable section

namespace BMSZ.Counting.CartanSp.Meta.Family
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open RealTorus
variable {t k : ℕ} {A L M : Type} [Fintype A] [AddMonoid L] [AddMonoid M]
  {m : Bool} {ξ : L →+ (Axis t k A → ℤ)} {w : Axis t k A → ℤ} (a : L) (j : M →+ L)

def restrict (γ : Family m ξ w) : Family m (ξ.comp j) (w + twice (ξ a)) where
  atWeight μ := γ.atWeight (a + j μ)
  translated μ β := by rw [map_add, ← add_assoc, γ.translated]; rfl
  differential μ := by
    simpa only [map_add, twice_add, add_assoc, AddMonoidHom.comp_apply] using
      γ.differential (a + j μ)
  deck μ := γ.deck _

theorem restrict_zero (γ : Family m ξ w) :
    (γ.restrict a j).atWeight 0 = γ.atWeight a := by simp [restrict]

theorem ordinary_restrict (γ : Family m ξ w) (μ : M) :
    (γ.restrict a j).ordinary.atWeight μ = (γ.ordinary.restrict a j).atWeight μ := by
  apply extend_injective m
  rw [← actual]
  exact γ.actual _

theorem bijective (m : Bool) (ξ : L →+ (Axis t k A → ℤ)) (w : Axis t k A → ℤ) :
    Function.Bijective (restrict (m := m) (ξ := ξ) (w := w) a j) := by
  constructor
  · intro x y he
    apply (normalize _ _ _).injective
    apply (Gamma.restriction a j ξ (w - correction m)).injective
    apply Gamma.ext
    exact ((ordinary_restrict a j x 0).symm.trans (by rw [he, ordinary_restrict]; rfl))
  · intro y
    let δ : Gamma (ξ.comp j) (w - correction m + twice (ξ a)) :=
      ⟨y.ordinary.atWeight, y.ordinary.translated, by
        rw [← add_sub_right_comm w (twice (ξ a)) (correction m)]
        exact y.ordinary.differential⟩
    let γ := (Gamma.restriction a j ξ (w - correction m)).symm δ
    refine ⟨lift γ, ext ?_⟩
    rw [restrict_zero]
    change extend m (γ.atWeight a) = _
    rw [← Gamma.restrict_zero a j γ]
    change extend m ((Gamma.restriction a j ξ _ γ).atWeight 0) = _
    rw [show Gamma.restriction a j ξ _ γ = δ from Equiv.apply_symm_apply _ _]
    exact y.lift_base

def restriction (m : Bool) (ξ : L →+ (Axis t k A → ℤ)) (w : Axis t k A → ℤ) :
    Family m ξ w ≃ Family m (ξ.comp j) (w + twice (ξ a)) :=
  Equiv.ofBijective _ (bijective a j m ξ w)

theorem restriction_apply (γ : Family m ξ w) (μ : M) :
    (restriction a j m ξ w γ).atWeight μ = γ.atWeight (a + j μ) := rfl

end BMSZ.Counting.CartanSp.Meta.Family
