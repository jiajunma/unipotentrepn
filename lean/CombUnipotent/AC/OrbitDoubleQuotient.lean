import CombUnipotent.AC.OrbitExtension

/-! # The residual quotient after both submodules
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R] {M : Type} [AddCommGroup M] [Module R M] (U V : Submodule R M)

theorem quotient_swap :
  Nonempty (((M ⧸ U) ⧸ V.map U.mkQ) ≃ₗ[R] ((M ⧸ V) ⧸ U.map V.mkQ)) := by
  exact Nonempty.intro
    ((Submodule.quotientQuotientEquivQuotientSup U V).trans
      ((Submodule.quotEquivOfEq _ _ (sup_comm U V)).trans
        (Submodule.quotientQuotientEquivQuotientSup V U).symm))

end BMSZ.AC.Orbit
