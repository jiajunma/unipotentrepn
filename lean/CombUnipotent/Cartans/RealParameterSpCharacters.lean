import CombUnipotent.Cartans.RealParameterSpDescent
import CombUnipotent.Cartans.RealParameterSpDifferential

/-! # Descent subtracts exactly one compact unit from each doubled genuine weight -/

noncomputable section

namespace BMSZ.Counting.CartanSp.Meta
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum RealTorus
variable {t k : ℕ} {A : Type} [Fintype A]

theorem extend_differential (m : Bool) (w : Axis t k A → ℤ) (χ : Base t k A →* ℂ) :
    Differential (extend m χ) w ↔ RealTorus.Differential χ (w - correction m) := by
  rw [differential_iff,RealTorus.differential_iff]
  apply forall_congr'
  intro v
  rw [extend_apply,phase_up,pairing_normalize,Complex.exp_sub]
  change _ * χ (exponential v) = _ ↔ _
  rw [eq_div_iff (Complex.exp_ne_zero _),mul_comm _ (χ _)]

theorem extend_translate (m : Bool) (χ : Base t k A →* ℂ) (n : Axis t k A → ℤ) :
    extend m (χ * algebraic n) = extend m χ * (algebraic n).comp (project t k A) := by
  apply MonoidHom.ext
  intro z
  rw [extend_apply,MonoidHom.mul_apply,MonoidHom.mul_apply,extend_apply,MonoidHom.comp_apply,
    mul_assoc]

def classify (m : Bool) (w : Axis t k A → ℤ) :
    {χ : Torus t k A →* ℂ // central m χ ∧ Differential χ w} ≃
    {χ : Base t k A →* ℂ // RealTorus.Differential χ (w - correction m)} where
  toFun χ := ⟨descend χ.property.1,(extend_differential _ _ _).mp
    (by rw [extend_descend]; exact χ.property.2)⟩
  invFun χ := ⟨extend m χ.val,extend_central _ _,(extend_differential _ _ _).mpr χ.property⟩
  left_inv χ := Subtype.ext (extend_descend χ.property.1)
  right_inv χ := Subtype.ext (extend_injective m (extend_descend (extend_central m χ.val)))

end BMSZ.Counting.CartanSp.Meta
