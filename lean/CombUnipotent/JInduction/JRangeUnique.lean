import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.RepresentationTheory.Intertwining
import CombUnipotent.JInduction.JRangeSupport
import CombUnipotent.JInduction.JRangeMove
import CombUnipotent.JInduction.JRangeInject

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra
variable {G : Type} [Group G]

/-- The translated group algebra element has a unique preimage exactly for coset support. -/
theorem integral_range_unique (K : Subgroup G) (u : G) (x : MonoidAlgebra ℂ G) : (∃! a : MonoidAlgebra ℂ K, (MonoidAlgebra.single u⁻¹ (1 : ℂ) * x) = MonoidAlgebra.mapDomainAlgHom ℂ ℂ K.subtype a) ↔ ∀ y : G, u⁻¹ * y ∉ K → x.coeff y = 0 := by
  constructor
  · intro h
    obtain ⟨a, ha, -⟩ := h
    have hex : ∃ b : MonoidAlgebra ℂ K,
        (MonoidAlgebra.single u⁻¹ (1 : ℂ) * x) =
          MonoidAlgebra.mapDomainAlgHom ℂ ℂ K.subtype b := ⟨a, ha⟩
    have hs := (integral_range_support K
      (MonoidAlgebra.single u⁻¹ (1 : ℂ) * x)).mp hex
    intro y hy
    have hz := hs (u⁻¹ * y) hy
    rw [integral_range_move] at hz
    simpa only [mul_inv_cancel_left] using hz
  · intro h
    have hex : ∃ a : MonoidAlgebra ℂ K,
        (MonoidAlgebra.single u⁻¹ (1 : ℂ) * x) =
          MonoidAlgebra.mapDomainAlgHom ℂ ℂ K.subtype a := by
      apply (integral_range_support K
        (MonoidAlgebra.single u⁻¹ (1 : ℂ) * x)).mpr
      intro z hz
      rw [integral_range_move u x z]
      exact h (u * z) (by simpa only [inv_mul_cancel_left] using hz)
    obtain ⟨a, ha⟩ := hex
    refine ⟨a, ha, ?_⟩
    intro b hb
    exact integral_range_injective K (hb.symm.trans ha)

end BMSZ.Counting.JInduction
