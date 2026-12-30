import CombUnipotent.Annihilator.DescentCoherent
import CombUnipotent.Annihilator.Numerator

/-! # The sign on a product is detected on its nonzero right factor
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
    {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
    (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)

attribute [local instance] Flag.Roots.centre_input Standards.highest_input

theorem factor_sign (w : R.weyl) (s : R.integralGroup lam) (d : ℕ)
    (l : B.h → ℂ) (p : B.Weight → ℂ) (hl : l ≠ 0)
    (hf : ∀ x ν, Z.numerator P c lam w d ν x = l x * p ν) :
    (∀ ν, Z.numerator P c lam w d ((s.val⁻¹).val ν) = -Z.numerator P c lam w d ν) ↔
      ∀ ν, p ((s.val⁻¹).val ν) = -p ν := by
  constructor
  · intro h ν
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hl
    change l x ≠ 0 at hx
    apply mul_left_cancel₀ hx
    have he := congrFun (h ν) x
    rw [Pi.neg_apply, hf, hf, ← mul_neg] at he
    exact he
  · intro h ν
    funext x
    rw [Pi.neg_apply, hf, hf, h, mul_neg]

end BMSZ.Counting.Continuation.AV.Standards
