import CombUnipotent.Cartans.RealTorusIntegral

/-! # The complete translated character family of Definition 4.2 -/

noncomputable section

namespace BMSZ.Counting.RealTorus
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Lines
variable {t s r : ℕ} {A L : Type} [Fintype A] [AddMonoid L]

/-- Identify the weight coset with its translation lattice via a fixed
base weight. Here ξ is the transported lattice map and w is twice the
image of the base weight plus twice the imaginary shift. -/
structure Gamma (ξ : L →+ (Axes t s r A → ℤ)) (w : Axes t s r A → ℤ) where
  atWeight : L → (Diagonal t s r A →* ℂ)
  translated (ν β : L) : atWeight (ν+β) = atWeight ν * algebraic (ξ β)
  differential (ν : L) : Differential (atWeight ν) (w + twice (ξ ν))

namespace Gamma

variable {ξ : L →+ (Axes t s r A → ℤ)} {w : Axes t s r A → ℤ}

theorem base_diff (γ : Gamma ξ w) : Differential (γ.atWeight 0) w := by
  have h : twice (ξ 0) = 0 := by ext; simp [twice]
  simpa only [h,add_zero] using γ.differential 0

theorem admissible (γ : Gamma ξ w) : Periodic w := γ.base_diff.periodic

theorem translate_base (γ : Gamma ξ w) (ν : L) :
    γ.atWeight ν = γ.atWeight 0 * algebraic (ξ ν) := by
  simpa using γ.translated 0 ν

@[ext] theorem ext {γ δ : Gamma ξ w} (h : γ.atWeight 0 = δ.atWeight 0) : γ = δ := by
  have he : γ.atWeight = δ.atWeight := by
    funext ν
    rw [γ.translate_base ν,δ.translate_base ν,h]
  cases γ
  cases δ
  cases he
  rfl

def extend (ξ : L →+ (Axes t s r A → ℤ)) (χ : Diagonal t s r A →* ℂ)
    (h : Differential χ w) : Gamma ξ w where
  atWeight ν := χ * algebraic (ξ ν)
  translated ν β := by rw [map_add,algebraic_add,mul_assoc]
  differential := fun ν ↦ h.translate (ξ ν)

theorem extend_zero (ξ : L →+ (Axes t s r A → ℤ)) (χ : Diagonal t s r A →* ℂ)
    (h : Differential χ w) : (extend ξ χ h).atWeight 0 = χ := by
  change χ * algebraic (ξ 0) = _
  rw [map_zero,algebraic_zero,mul_one]

def base (ξ : L →+ (Axes t s r A → ℤ)) (w : Axes t s r A → ℤ) :
    Gamma ξ w ≃ {χ : Diagonal t s r A →* ℂ // Differential χ w} where
  toFun γ := ⟨γ.atWeight 0,γ.base_diff⟩
  invFun χ := extend ξ χ.val χ.property
  left_inv _ := ext (extend_zero _ _ _)
  right_inv χ := Subtype.ext (extend_zero ξ χ.val χ.property)

def split (γ : Gamma ξ w) : ComponentChar A := (γ.atWeight 0).comp (signs t s r)

def components (ξ : L →+ (Axes t s r A → ℤ)) (hw : Periodic w) :
    Gamma ξ w ≃ ComponentChar A := (base ξ w).trans (characters hw)

theorem split_injective : Function.Injective (split (ξ := ξ) (w := w)) :=
  fun _ _ h ↦ ext (Differential.unique (base_diff _) (base_diff _) h)

theorem nonempty (ξ : L →+ (Axes t s r A → ℤ)) (w : Axes t s r A → ℤ) :
    Nonempty (Gamma ξ w) ↔ Periodic w :=
  ⟨fun ⟨γ⟩ ↦ γ.admissible,fun h ↦ ⟨(components ξ h).symm 1⟩⟩

end Gamma

end BMSZ.Counting.RealTorus
