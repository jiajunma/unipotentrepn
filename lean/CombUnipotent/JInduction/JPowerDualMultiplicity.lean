import CombUnipotent.Annihilator.CorootComparison
import CombUnipotent.Annihilator.CartanPolynomial
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RepresentationTheory.Character
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.JPowerDualTrace
import CombUnipotent.JInduction.JPowerDualCount

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Flag.Roots

open Module
open scoped Classical

variable {D : LieData} {B : Flag D} {X : Type} [AddCommGroup X] [Module ℂ X]

/-- A finite Weyl type and its dual have equal multiplicity in every actual symmetric power. -/
theorem symmetric_dual_multiplicity (R : B.Roots) (d : ℕ) [FiniteDimensional ℂ X] (U : Representation ℂ R.weyl X) : finrank ℂ (U.dual.IntertwiningMap (R.symmetric d)) = finrank ℂ (U.IntertwiningMap (R.symmetric d)) := by
  have := R.root_geometry.finite
  letI := Fintype.ofFinite ↥R.weyl
  have := Powers.finite (E := B.h) ⊤ d
  exact BMSZ.Counting.JInduction.symmetric_dual_count (Y := ↥(Powers.space (E := B.h) ⊤ d)) U (R.symmetric d) (symmetric_dual_trace R d)

end BMSZ.Counting.Continuation.AV.Flag.Roots
