import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-! # The quotient by the next layer -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module

/-- The quotient inside the larger submodule has the next submodule as its kernel. -/
theorem inclusion_quotient_exact {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {U W : Submodule R M} (h : U ≤ W) :
  Function.Exact (Submodule.inclusion h)
      (U.comap W.subtype).mkQ := by
  apply LinearMap.exact_iff.mpr
  rw [Submodule.ker_mkQ]
  ext x
  constructor
  · intro hx
    exact ⟨⟨x.val, hx⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact y.property

end BMSZ.Orbit.Eigenflag
