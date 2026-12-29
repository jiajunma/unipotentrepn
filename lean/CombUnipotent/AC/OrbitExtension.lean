import CombUnipotent.AC.OrbitSubquotients

/-! # Testing membership by kernels and images
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R] {D S : ModuleCat.{0} R → Prop}
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem by_image (hs : subquotients S) (he : extensionsIn D S)
    (f : M →ₗ[R] N) (hm : D (ModuleCat.of R M)) (hk : S (ModuleCat.of R f.ker))
    (hi : S (ModuleCat.of R f.range)) : S (ModuleCat.of R M) :=
  he _ hm f.ker hk (iso_member hs f.quotKerEquivRange.symm hi)

theorem above_quotient (hs : subquotients S) (he : extensionsIn D S)
    (U V : Submodule R M) (hd : D (ModuleCat.of R (M ⧸ U)))
    (hi : S (ModuleCat.of R (V.map U.mkQ))) (hq : S (ModuleCat.of R (M ⧸ (U ⊔ V)))) :
    S (ModuleCat.of R (M ⧸ U)) :=
  he _ hd (V.map U.mkQ) hi
    (iso_member hs (Submodule.quotientQuotientEquivQuotientSup U V).symm hq)

theorem preimage_quotient (hs : subquotients S) (f : M →ₗ[R] N) (V : Submodule R N)
    (hn : S (ModuleCat.of R (N ⧸ V))) : S (ModuleCat.of R (M ⧸ V.comap f)) := by
  have a := quotient_of_map hs (V.mkQ.comp f) hn
  rwa [LinearMap.ker_comp, Submodule.ker_mkQ] at a

end BMSZ.AC.Orbit
