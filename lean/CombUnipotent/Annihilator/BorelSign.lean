import CombUnipotent.Annihilator.BorelTrace
import CombUnipotent.Annihilator.HighestWeight

/-!
# The two possible signs of an adjoint weight

The given Cartan is nilpotent and lies in the specified maximal
solvable subalgebra. Its action on that subalgebra recovers the
opposite weight of a root vector outside the Borel.
-/

namespace BMSZ.Counting.Continuation.AV.Flag

variable {D : LieData} (B : Flag D)

theorem mem_borel_of_orthogonal {x : D.L}
    (hx : ∀ y z : B.b, killingForm ℂ D.L x ⁅y.val,z.val⁆ = 0) :
    x ∈ B.b := by
  let := B.solvable
  exact mem_of_borel_trace B.b B.maximal hx

theorem positive_or_neg_of_hasRoot {α : B.Weight} {x : D.L} (ha : α ≠ 0)
    (hx : B.HasRoot α x) : B.Positive α ∨ B.Positive (-α) := by
  by_cases h : x ∈ B.b
  · exact .inl ⟨ha, x, h, hx⟩
  let := B.solvable
  let := B.cartan
  obtain ⟨v, hv, hv0, he⟩ := opposite_weight B.b B.maximal B.h B.le α h hx.2
  exact .inr ⟨neg_ne_zero.mpr ha, v, hv, hv0, he⟩

end BMSZ.Counting.Continuation.AV.Flag
