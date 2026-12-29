import CombUnipotent.AC.OrbitMeet
import CombUnipotent.AC.OrbitDoubleQuotient
import CombUnipotent.AC.OrbitImageQuotient
import CombUnipotent.AC.OrbitFiltration

/-! # Refining a filtration at an arbitrary submodule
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
theorem total.split (t : total D S v X d) (V : Submodule R X) :
    ∃ b c, total D S v (ModuleCat.of R V) b ∧
      total D S v (ModuleCat.of R (X ⧸ V)) c ∧ d = b + c := by
  induction t with
  | leaf hx ht =>
    obtain ⟨a,b⟩ := hd.2 _ hx V
    obtain ⟨p,q⟩ := (single_parts hs).2 _ ht V
    exact ⟨_,_,.leaf a p,.leaf b q,single_split hd hs he hp hz h hc hx ht V⟩
  | join hx U _ _ l r =>
    obtain ⟨a,b,ta,tb,hab⟩ := l (V.comap U.subtype)
    obtain ⟨c,d,tc,td,hcd⟩ := r (V.map U.mkQ)
    obtain ⟨i⟩ := intersection_swap U V
    obtain ⟨j⟩ := cross_quotient U V
    obtain ⟨k⟩ := cross_quotient V U
    obtain ⟨e⟩ := quotient_swap U V
    obtain ⟨hv,hq⟩ := hd.2 _ hx V
    refine ⟨a+c,b+d,.join hv (U.comap V.subtype) ?_ ?_,.join hq (U.map V.mkQ) ?_ ?_, ?_⟩
    · exact total.iso hd hs he hp hz h hc ta i
    · exact total.iso hd hs he hp hz h hc tc k.symm
    · exact total.iso hd hs he hp hz h hc tb j
    · exact total.iso hd hs he hp hz h hc td e
    · rw [hab,hcd,add_add_add_comm]

include hd hs he hp hz h hc in
theorem total.unique (p : total D S v X d) (q : total D S v X e) : d = e := by
  induction p generalizing e with
  | leaf _ ht => exact (total.of_single hd hs he hp hz h hc q ht).symm
  | join _ U _ _ l r =>
    obtain ⟨a,b,ta,tb,rfl⟩ := total.split hd hs he hp hz h hc q U
    rw [l ta, r tb]

end BMSZ.AC.Orbit
