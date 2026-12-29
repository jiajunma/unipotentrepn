import CombUnipotent.AC.OrbitDifference
import CombUnipotent.AC.OrbitZero
import CombUnipotent.AC.OrbitIsomorphism

/-! # Agreement after an automorphism of the target
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R] {G : Type*} [AddCommGroup G] {v : ModuleCat.{0} R → G}
    {D S : ModuleCat.{0} R → Prop}
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (hd : subquotients D) (hs : subquotients S) (he : extensionsIn D S)
    (hz : ∀ X : ModuleCat.{0} R, Subsingleton X → S X)
    (h : additive S v) (hm : D (ModuleCat.of R M)) (hn : D (ModuleCat.of R N))

include hd hs he hz h hm hn in
theorem same_index_after (f g : M →ₗ[R] N) (hf : away S f) (hg : away S g)
    (a : N ≃ₗ[R] N) (hi : S (ModuleCat.of R (f - a.toLinearMap.comp g).range)) :
    index v f = index v g := by
  have ha := away_iso hz a
  have hc := away_comp g a.toLinearMap hd hs he hm hn hg ha
  have hi' := same_index hd hs he hz h hm hn f _ hf hc hi
  rwa [open_index g a.toLinearMap h hg ha hc,
    index_equivalence (value_trivial hz h) a, zero_add] at hi'

end BMSZ.AC.Orbit
