import Mathlib.Algebra.Polynomial.Derivative
import CombUnipotent.Annihilator.HarishChandra
import CombUnipotent.Annihilator.PBW

/-! # The action of the connected adjoint group on two-sided ideals -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Module
open scoped Classical

/-- The precise inner-automorphism assertion used with Harish-Chandra's class.
The algebra action only has to agree on Lie generators. -/
def InnerStability (D : LieData) : Prop :=
  ∀ (a : Module.End ℂ D.L) (t : D.U ≃ₐ[ℂ] D.U), D.Inner a →
    (∀ X, t (D.gen X) = D.gen (a X)) →
      ∀ J : TwoSidedIdeal D.U, ∀ u ∈ J, t u ∈ J

end BMSZ.Counting.Continuation.AV
