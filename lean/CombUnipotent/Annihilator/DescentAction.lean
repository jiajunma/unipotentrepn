import CombUnipotent.Annihilator.DescentCoherent
import CombUnipotent.Annihilator.Numerator

/-! # Transport of the second argument of a numerator
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
    {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
    (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)

attribute [local instance] Flag.Roots.centre_input Standards.highest_input

theorem numerator_action (w : R.weyl) (s : R.integralGroup lam) (d : ℕ) (ν : B.Weight) :
    Z.matrix P c lam (rightAction P c lam s (Z.irreducible P c lam w)) ((⇑ν : B.h → ℂ)^d) =
      Z.numerator P c lam w d ((s.val⁻¹).val ν) := by
  rw [Z.matrix_right P c lam, mul_apply_eq_comp, R.on_power]
  simp only [Standards.numerator]

end BMSZ.Counting.Continuation.AV.Standards
