import CombUnipotent.Annihilator.CorootComparison
import CombUnipotent.Annihilator.CartanPolynomial
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RepresentationTheory.Character
import CombUnipotent.JInduction.JPowerDualImage
import CombUnipotent.JInduction.JPowerDualModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Flag.Roots

open Module
open scoped Classical

variable {D : LieData} {B : Flag D} {X : Type} [AddCommGroup X] [Module ℂ X]

/-- The kernel transform is surjective into the actual space. -/
theorem symmetric_dual_onto (R : B.Roots) (K : D.InvariantForm) (d : ℕ) (L : Dual ℂ ↥(Powers.space (E := B.h) ⊤ d) →ₗ[ℂ] ↥(Powers.space (E := B.h) ⊤ d)) (hL : ∀ f, (L f).val = symmetricFunctional K d f) : Function.Surjective L := by
  intro p
  obtain ⟨q, ⟨f, hf⟩, hq⟩ := symmetric_dual_image R K d L hL p.property
  refine ⟨f, ?_⟩
  rw [hf]
  exact Subtype.ext hq

end BMSZ.Counting.Continuation.AV.Flag.Roots
