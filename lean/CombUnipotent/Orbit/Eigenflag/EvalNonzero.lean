import Mathlib.Algebra.Algebra.Hom

/-! # The common transverse parameter on a graph -/

namespace BMSZ.Orbit.Eigenflag

/-- The affine parameter survives every evaluation over a transverse field
in which the parameter of the base survives. -/
theorem eval_nonzero {R A B K : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing K]
    [Algebra R B] [Algebra A B] [Algebra R K] {s : A} {u : R}
    (hs : algebraMap A B s = algebraMap R B u) (hu : algebraMap R K u ≠ 0)
    (χ : B →ₐ[R] K) : χ (algebraMap A B s) ≠ 0 := by
  rw [hs, χ.commutes]
  exact hu

end BMSZ.Orbit.Eigenflag
