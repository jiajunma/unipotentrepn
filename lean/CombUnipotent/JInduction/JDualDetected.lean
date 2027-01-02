import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Dual.Lemmas
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.JDualEvaluate

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G X Y : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]

/-- A nonzero projected vector detects the action on the dual. -/
theorem right_dual_detected (U : Representation ℂ G X) (F : MonoidAlgebra ℂ G →ₗ[ℂ] X) (hf : ∀ g : G, F (MonoidAlgebra.single g 1) = U g⁻¹ (F 1)) (a : MonoidAlgebra ℂ G) (ha : F a ≠ 0) : U.dual.asAlgebraHom a ≠ 0 := by
  intro hz
  apply ha
  apply (Module.forall_dual_apply_eq_zero_iff ℂ (F a)).mp
  intro φ
  simp [right_dual_evaluate U F hf a φ, hz]

end BMSZ.Counting.JInduction
