import CombUnipotent.Classical.Trace
import Mathlib.LinearAlgebra.Pi

/-! # The signed Cartan action on a commutator -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Minus theta on the orbit direction is theta on its generator. -/
theorem cartan_orbit_bracket {C : ClassicalSpace V} {T : Module.End ℂ V} (ht : T ∈ C.p) (D : Module.End ℂ V) :
  -C.theta ⁅D,T⁆ = ⁅C.theta D,T⁆ := by
  rw [Ring.lie_def, Ring.lie_def, map_sub, C.theta_mul, C.theta_mul,
    (C.mem_p.mp ht).2, mul_neg, neg_mul, neg_sub_neg, neg_sub]

end BMSZ.Orbit.Eigenflag
