import CombUnipotent.Annihilator.CorootComparison
import CombUnipotent.Annihilator.CartanPolynomial
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RepresentationTheory.Character
import CombUnipotent.JInduction.JPowerDualUpgrade
import CombUnipotent.JInduction.JPowerDualRange
import CombUnipotent.JInduction.JPowerDualOnto
import CombUnipotent.JInduction.JPowerDualEquivariant
import CombUnipotent.JInduction.JPowerDualModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Flag.Roots

open Module
open scoped Classical

variable {D : LieData} {B : Flag D} {X : Type} [AddCommGroup X] [Module ℂ X]

/-- Every invariant form realizes the dual equivalence by evaluation on its pure powers. -/
theorem symmetric_dual_realization (R : B.Roots) (K : D.InvariantForm) (d : ℕ) : ∃ e : Representation.Equiv (R.symmetric d).dual (R.symmetric d), ∀ f, (e f).val = symmetricFunctional K d f := by
  have := Powers.finite (E := B.h) ⊤ d
  let L : Dual ℂ ↥(Powers.space (E := B.h) ⊤ d) →ₗ[ℂ] ↥(Powers.space (E := B.h) ⊤ d) :=
    (symmetricFunctional K d).codRestrict (Powers.space (E := B.h) ⊤ d)
      (symmetric_dual_range (B := B) K d)
  have hL : ∀ f, (L f).val = symmetricFunctional K d f := fun _ => rfl
  obtain ⟨e, he⟩ := BMSZ.Counting.JInduction.symmetric_dual_upgrade
    (X := ↥(Powers.space (E := B.h) ⊤ d)) (R.symmetric d) L
    (symmetric_dual_onto R K d L hL)
    (symmetric_dual_equivariant R K d L hL)
  refine ⟨e, fun f => ?_⟩
  rw [he f]
  exact hL f

end BMSZ.Counting.Continuation.AV.Flag.Roots
