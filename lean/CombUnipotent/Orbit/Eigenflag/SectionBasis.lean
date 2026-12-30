import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-! # A section from chosen basis lifts -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module

/-- The linear extension of arbitrary basis lifts is a section. -/
theorem section_basis {R M N ι : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (g : M →ₗ[R] N)
    (b : Basis ι R N) (v : ι → M) (h : ∀ i, g (v i) = b i) :
  g.comp (b.constr R v) = LinearMap.id := by
  apply b.ext
  intro i
  rw [LinearMap.comp_apply, b.constr_basis, h, LinearMap.id_apply]

end BMSZ.Orbit.Eigenflag
