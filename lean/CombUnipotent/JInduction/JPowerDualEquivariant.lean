import CombUnipotent.Annihilator.CorootComparison
import CombUnipotent.Annihilator.CartanPolynomial
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RepresentationTheory.Character
import CombUnipotent.JInduction.JPowerDualTranslate
import CombUnipotent.JInduction.JPowerDualModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Flag.Roots

open Module
open scoped Classical

variable {D : LieData} {B : Flag D} {X : Type} [AddCommGroup X] [Module ℂ X]

/-- The transform intertwines the dual action with the polynomial action. -/
theorem symmetric_dual_equivariant (R : B.Roots) (K : D.InvariantForm) (d : ℕ) (L : Dual ℂ ↥(Powers.space (E := B.h) ⊤ d) →ₗ[ℂ] ↥(Powers.space (E := B.h) ⊤ d)) (hL : ∀ f, (L f).val = symmetricFunctional K d f) (g : R.weyl) (f : Dual ℂ ↥(Powers.space (E := B.h) ⊤ d)) : L ((R.symmetric d).dual g f) = (R.symmetric d) g (L f) := by
  have := Powers.finite (E := B.h) ⊤ d
  apply Subtype.ext
  funext x
  change (L ((R.symmetric d).dual g f)).val x =
    (L f).val (R.transpose g x)
  rw [hL ((R.symmetric d).dual g f), hL f]
  change f ((R.symmetric d) (g⁻¹) (symmetricKernel K d x)) =
    f (symmetricKernel K d (R.transpose g x))
  rw [symmetric_dual_translate R K d g x]

end BMSZ.Counting.Continuation.AV.Flag.Roots
