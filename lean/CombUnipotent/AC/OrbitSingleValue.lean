import CombUnipotent.AC.OrbitSingle
import CombUnipotent.AC.OrbitFactorValue

/-! # Independence of the value under isomorphism and splitting of one factor
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R] {G : Type*} [AddCommGroup G] {v : ModuleCat.{0} R → G}
    {D S : ModuleCat.{0} R → Prop} {X Y Z : ModuleCat.{0} R} {d e : G}


variable (hd : subquotients D) (hs : subquotients S) (he : extensionsIn D S)
    (hp : ∀ U V : ModuleCat.{0} R, D U → D V → D (ModuleCat.of R (U × V)))
    (hz : ∀ U : ModuleCat.{0} R, Subsingleton U → S U)
    (h : additive S v)

variable (hc : scalarComparison D S)

include hd hs he hp hz h hc in
theorem single_split (hx : D X) (ht : single S X) (U : Submodule R X) :
    factorValue D S v X = factorValue D S v (ModuleCat.of R U) +
      factorValue D S v (ModuleCat.of R (X ⧸ U)) := by
  by_cases hx' : S X
  · obtain ⟨hu,hq⟩ := hs.2 X hx' U
    simpa only [factorValue, if_pos hx', if_pos hu, if_pos hq] using h.2 X hx' U
  exact elementary_split hd hs he hp hz h hc hx ⟨hx',ht⟩ U

include hd hs he hp hz h hc in
theorem single_iso (hx : D X) (ht : single S X) (e : X ≃ₗ[R] Y) :
    factorValue D S v X = factorValue D S v Y := by
  by_cases hy : S Y
  · simpa only [factorValue, if_pos hy, if_pos (hs.1 e.symm hy)] using h.1 e
  have hn : ¬ S X := fun a ↦ hy (hs.1 e a)
  have hdy := hd.1 e hx
  have hty : elementary S Y := ⟨hy, (single_parts hs).1 e ht⟩
  have c := compares.of_map (Y := Y) h hz hx e.toLinearMap (away_iso hz e)
  have a := compares.distance_add hd hs he hp hz h hx hdy (hc Y hdy hty) c
  rw [index_equivalence (value_trivial hz h), add_zero] at a
  simpa only [factorValue, if_neg hy, if_neg hn] using a.symm

end BMSZ.AC.Orbit
