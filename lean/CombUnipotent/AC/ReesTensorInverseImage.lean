import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Finite generation of the inverse image in an embedded family
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module TensorProduct
open scoped TensorProduct Classical

variable {k P : Type} [Field k] [CommRing P] [Algebra k P]
    {E : Type} [AddCommGroup E] [Module k E]

theorem finite_preimage [IsNoetherianRing P] {M : Type} [AddCommGroup M] [Module P M]
    (j : M →ₗ[P] (P ⊗[k] E))
    (hj : Function.Injective j)
    (S : Submodule P (P ⊗[k] E))
    (hs : S.FG) :
  (S.comap j).FG := by
  exact Submodule.fg_of_fg_map_injective j hj (hs.of_le (Submodule.map_comap_le j S))

end BMSZ.AC.Rees
