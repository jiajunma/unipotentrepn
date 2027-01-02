import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Subrepresentation
import CombUnipotent.JInduction.First
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.GeneratedModel
import CombUnipotent.JInduction.JIntegralTranslate

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra
variable {H G V W : Type} [Group H] [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The inverse translate changes the column vector and preserves the functional. -/
theorem integral_translate_rank (φ : H →* G) (P : Representation ℂ G V) (u : G) (c : MonoidAlgebra ℂ G) (a : MonoidAlgebra ℂ H) (h : MonoidAlgebra.single u⁻¹ (1 : ℂ) * c = MonoidAlgebra.mapDomainAlgHom ℂ ℂ φ a) (v : V) (f : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hr : ∀ x, P.asAlgebraHom c x = f x • v) : P u⁻¹ v ≠ 0 ∧ ∀ x, Representation.asAlgebraHom (P.comp φ) a x = f x • P u⁻¹ v := by
  constructor
  · intro hzero
    apply hv
    calc
      v = P u (P u⁻¹ v) := by
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
          Module.End.one_apply]
      _ = 0 := by rw [hzero, map_zero]
  · intro x
    rw [integral_translate_action φ P u c a h x, hr x, map_smul]

end BMSZ.Counting.JInduction
