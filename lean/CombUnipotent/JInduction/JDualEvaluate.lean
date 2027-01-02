import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Dual.Lemmas
import CombUnipotent.JInduction.Passage

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G X Y : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]

/-- Evaluation of a right intertwiner on the group basis determines every dual pairing. -/
theorem right_dual_evaluate (U : Representation ℂ G X) (F : MonoidAlgebra ℂ G →ₗ[ℂ] X) (hf : ∀ g : G, F (MonoidAlgebra.single g 1) = U g⁻¹ (F 1)) (a : MonoidAlgebra ℂ G) (φ : Module.Dual ℂ X) : φ (F a) = (U.dual.asAlgebraHom a φ) (F 1) := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
      change φ (F (MonoidAlgebra.single g 1)) =
        (U.dual.asAlgebraHom (MonoidAlgebra.single g 1) φ) (F 1)
      rw [Representation.asAlgebraHom_single_one]
      exact congrArg φ (hf g)
  | add a b ha hb =>
      simp only [map_add, LinearMap.add_apply, ha, hb]
  | smul r a ha =>
      simp only [map_smul, LinearMap.smul_apply, ha]

end BMSZ.Counting.JInduction
