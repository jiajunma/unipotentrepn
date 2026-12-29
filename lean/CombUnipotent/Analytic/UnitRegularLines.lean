import CombUnipotent.Analytic.UnitGeometry
import CombUnipotent.Analytic.RegularActions
import CombUnipotent.Analytic.UnitConjugation
import CombUnipotent.Analytic.UnitLines
import CombUnipotent.Analytic.UnitLocal

/-! # Action of conjugation in the regular module and paths on nonsingular lines -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem regular_nilpotent_iff {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (x : R) :
    IsNilpotent (leftOp x) ↔ IsNilpotent x := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h := congrArg (fun f : R →L[ℂ] R => f 1) hn
    change (leftOp x ^ n) 1 = 0 at h
    rw [leftOp_pow, mul_one] at h
    exact h
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    apply ContinuousLinearMap.ext
    intro v
    change (leftOp x ^ n) v = 0
    rw [leftOp_pow, hn, zero_mul]

end BMSZ.Counting.Analytic
