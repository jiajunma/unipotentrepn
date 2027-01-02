import CombUnipotent.Annihilator.CorootComparison
import CombUnipotent.Annihilator.CartanPolynomial
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RepresentationTheory.Character
import CombUnipotent.JInduction.JPowerDualRealization

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Flag.Roots

open Module
open scoped Classical

variable {D : LieData} {B : Flag D} {X : Type} [AddCommGroup X] [Module ℂ X]

/-- A symmetric power has equal finite traces on an element and its inverse. -/
theorem symmetric_dual_trace (R : B.Roots) (d : ℕ) (g : R.weyl) :
    (R.symmetric d).character g⁻¹ = (R.symmetric d).character g := by
  have := Powers.finite (E := B.h) ⊤ d
  obtain ⟨K⟩ := D.invariant_form B.reductive
  obtain ⟨e, _⟩ := symmetric_dual_realization R K d
  rw [← Representation.char_dual, Representation.char_iso e]

end BMSZ.Counting.Continuation.AV.Flag.Roots
