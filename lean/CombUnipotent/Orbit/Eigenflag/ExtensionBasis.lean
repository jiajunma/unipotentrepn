import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-! # A basis of a split extension -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module

/-- Transport the product basis across the splitting of the exact sequence. -/
theorem extension_basis {R U M N ι κ : Type*} [CommRing R] [AddCommGroup U] [AddCommGroup M]
    [AddCommGroup N] [Module R U] [Module R M] [Module R N]
    (f : U →ₗ[R] M) (g : M →ₗ[R] N) (he : Function.Exact f g)
    (hf : Function.Injective f) (l : N →ₗ[R] M) (hl : g.comp l = LinearMap.id)
    (a : Basis ι R U) (b : Basis κ R N) :
  Nonempty (Basis (ι ⊕ κ) R M) := by
  exact ⟨(a.prod b).map ((he.splitSurjectiveEquiv hf) ⟨l, hl⟩).val.symm⟩

end BMSZ.Orbit.Eigenflag
