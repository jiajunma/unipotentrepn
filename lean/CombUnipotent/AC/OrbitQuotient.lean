import CombUnipotent.AC.OrbitImage

/-! # Splitting the class of a quotient by the image of a submodule
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R] {G : Type*} [AddCommGroup G] {S : ModuleCat.{0} R → Prop}
    {v : ModuleCat.{0} R → G}
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem value_quotient (h : additive S v) (U V : Submodule R M)
    (hu : S (ModuleCat.of R (M ⧸ U))) :
    v (ModuleCat.of R (M ⧸ U)) =
      v (ModuleCat.of R (V.map U.mkQ)) + v (ModuleCat.of R (M ⧸ (U ⊔ V))) :=
  (h.2 (ModuleCat.of R (M ⧸ U)) hu (V.map U.mkQ)).trans
    (congrArg (fun b ↦ v (ModuleCat.of R (V.map U.mkQ)) + b)
      (iso_value h.1 (Submodule.quotientQuotientEquivQuotientSup U V)))

end BMSZ.AC.Orbit
