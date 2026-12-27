import CombUnipotent.Cartans.RealParameterSpCharacters

/-! # Equivalence of all lifted character families and ordinary twisted families -/

noncomputable section

namespace BMSZ.Counting.CartanSp.Meta
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum RealTorus
variable {t k : ℕ} {A : Type} [Fintype A]

variable {L : Type} [AddMonoid L]

/-- The complete family on the twofold cover. Ordinary characters are
the case of trivial central sign. -/
structure Family (m : Bool) (ξ : L →+ (Axis t k A → ℤ)) (w : Axis t k A → ℤ) where
  atWeight : L → (Torus t k A →* ℂ)
  translated (ν β : L) : atWeight (ν+β) =
    atWeight ν * (algebraic (ξ β)).comp (project t k A)
  differential (ν : L) : Differential (atWeight ν) (w + twice (ξ ν))
  deck (ν : L) : central m (atWeight ν)

namespace Family
variable {m : Bool} {ξ : L →+ (Axis t k A → ℤ)} {w : Axis t k A → ℤ}

def lift (γ : Gamma ξ (w - correction m)) : Family m ξ w where
  atWeight ν := extend m (γ.atWeight ν)
  translated ν β := by rw [γ.translated,extend_translate]
  differential ν := by
    rw [extend_differential,add_sub_right_comm]
    exact γ.differential ν
  deck _ := extend_central _ _

theorem base_differential (γ : Family m ξ w) : Differential (γ.atWeight 0) w := by
  have h : twice (ξ 0) = 0 := by ext; simp [twice]
  simpa only [h,add_zero] using γ.differential 0

def ordinary (γ : Family m ξ w) : Gamma ξ (w - correction m) :=
  (Gamma.base _ _).symm (classify m w ⟨γ.atWeight 0,γ.deck 0,γ.base_differential⟩)

theorem lift_base (γ : Family m ξ w) :
    extend m (γ.ordinary.atWeight 0) = γ.atWeight 0 := by
  have he := (Gamma.base ξ _).apply_symm_apply
    (classify m w ⟨γ.atWeight 0,γ.deck 0,γ.base_differential⟩)
  have h : γ.ordinary.atWeight 0 = descend (γ.deck 0) := congrArg Subtype.val he
  rw [h,extend_descend]

@[ext] theorem ext {γ δ : Family m ξ w} (h : γ.atWeight 0 = δ.atWeight 0) : γ = δ := by
  have he : γ.atWeight = δ.atWeight := by
    funext ν
    have he := γ.translated 0 ν
    rw [h,← δ.translated,zero_add] at he
    exact he
  cases γ
  cases δ
  cases he
  rfl

def normalize (m : Bool) (ξ : L →+ (Axis t k A → ℤ)) (w : Axis t k A → ℤ) :
    Family m ξ w ≃ Gamma ξ (w - correction m) where
  toFun := ordinary
  invFun := lift
  left_inv γ := ext (lift_base γ)
  right_inv γ := Gamma.ext (extend_injective m (lift_base (lift γ)))

theorem actual (γ : Family m ξ w) (ν : L) :
    γ.atWeight ν = extend m (γ.ordinary.atWeight ν) :=
  congrArg (fun δ : Family m ξ w ↦ δ.atWeight ν) ((normalize m ξ w).symm_apply_apply γ).symm
end Family

end BMSZ.Counting.CartanSp.Meta
