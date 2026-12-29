import CombUnipotent.AC.OrbitDistance
import CombUnipotent.AC.OrbitPointUnique
import CombUnipotent.AC.OrbitProject
import CombUnipotent.AC.OrbitInclude
import CombUnipotent.AC.OrbitSmallSub
import CombUnipotent.AC.OrbitSmallQuotient

/-! # Refining an elementary factor along an open orbit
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

/-- A value for a small or elementary subquotient. -/
def factorValue (D S : ModuleCat.{0} R → Prop) (v : ModuleCat.{0} R → G)
    (X : ModuleCat.{0} R) : G :=
  if S X then v X else distance D S v X

include hd hs he hp hz h hc in
theorem elementary_split (hx : D X) (ht : elementary S X) (U : Submodule R X) :
    factorValue D S v X = factorValue D S v (ModuleCat.of R U) +
      factorValue D S v (ModuleCat.of R (X ⧸ U)) := by
  obtain ⟨hu,hq⟩ := hd.2 X hx U
  rcases ht.2 U with a | b
  · have hn : ¬ S (ModuleCat.of R (X ⧸ U)) := fun b ↦ ht.1 (he X hx U a b)
    have c := compares.of_map (Y := ModuleCat.of R (X ⧸ U)) h hz hx U.mkQ (away_proj hz U a)
    have r := compares.distance_add hd hs he hp hz h hq hx (hc X hx ht) c.symm
    rw [index_projection (value_trivial hz h), neg_neg, add_comm] at r
    simpa only [factorValue, if_neg ht.1, if_pos a, if_neg hn] using r
  · have hn : ¬ S (ModuleCat.of R U) := fun a ↦ ht.1 (he X hx U a b)
    have c := compares.of_map (Y := X) h hz hu U.subtype (away_incl hz U b)
    have r := compares.distance_add hd hs he hp hz h hu hx (hc X hx ht) c
    rw [index_inclusion (value_trivial hz h)] at r
    simpa only [factorValue, if_neg ht.1, if_pos b, if_neg hn] using r

end BMSZ.AC.Orbit
