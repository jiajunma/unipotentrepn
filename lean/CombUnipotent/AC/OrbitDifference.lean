import CombUnipotent.AC.OrbitAwayComposition
import CombUnipotent.AC.OrbitOpenIndex
import CombUnipotent.AC.OrbitSmallQuotient

/-! # Indices of maps which agree on the open set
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
theorem same_index (f g : M →ₗ[R] N) (hf : away S f) (hg : away S g)
    (hi : S (ModuleCat.of R (f-g).range)) : index v f = index v g := by
  let U := (f-g).range
  have hp := away_proj hz U hi
  have a := open_index f U.mkQ h hf hp
    (away_comp f U.mkQ hd hs he hm (quot_member hd hn U) hf hp)
  have b := open_index g U.mkQ h hg hp
    (away_comp g U.mkQ hd hs he hm (quot_member hd hn U) hg hp)
  have eq : U.mkQ.comp f = U.mkQ.comp g := by
    ext x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← sub_eq_zero, ← map_sub,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨x, rfl⟩
  rw [eq, b] at a
  exact (add_left_cancel a).symm

end BMSZ.AC.Orbit
