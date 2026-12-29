import CombUnipotent.AC.ReesSubalgebra

/-! # The constant coefficient in the Rees parameter ideal -/

namespace BMSZ.AC.Saturation.Rees
open Polynomial BMSZ.AC.Saturation.Rees
open scoped Classical

theorem term_zero {k R : Type} [Field k] [Ring R] [Algebra k R] (F : ℕ → Submodule k R)
    [SetLike.GradedMonoid F] (h : Monotone F) (x : F 0) :
  term F 0 x ∈ (parameter F h).power 1 ↔ x.val = 0 :=
  by
    constructor
    · intro hx
      have h0 := ((in_parameter F h _).mp hx).1
      change (monomial 0 x.val).coeff 0 = 0 at h0
      simpa only [Polynomial.coeff_monomial_same] using h0
    · intro hx
      have ht : term F 0 x = 0 := by
        apply Subtype.ext
        change monomial 0 x.val = 0
        rw [hx, map_zero]
      rw [ht]
      exact ((parameter F h).power 1).zero_mem

end BMSZ.AC.Saturation.Rees
