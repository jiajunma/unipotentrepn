import CombUnipotent.AC.OrbitRepresentatives
import CombUnipotent.AC.OrbitCompareUnique
import CombUnipotent.AC.OrbitElementary

/-! # Distance from a chosen representative
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R] {G : Type*} [AddCommGroup G] {v : ModuleCat.{0} R → G}
    {D S : ModuleCat.{0} R → Prop} {X Y Z : ModuleCat.{0} R} {d e : G}



/-- The value attached to an elementary factor relative to the chosen
representative of its open restriction. -/
def distance (D S : ModuleCat.{0} R → Prop) (v : ModuleCat.{0} R → G)
    (X : ModuleCat.{0} R) : G :=
  if h : ∃ d, compares D S v (representative (sources D S v X)) X d then h.choose else 0

variable (hd : subquotients D) (hs : subquotients S) (he : extensionsIn D S)
    (hp : ∀ U V : ModuleCat.{0} R, D U → D V → D (ModuleCat.of R (U × V)))
    (hz : ∀ U : ModuleCat.{0} R, Subsingleton U → S U)
    (h : additive S v)


include hz in
theorem distance_spec (hx : D X) :
    compares D S v (representative (sources D S v X)) X (distance D S v X) := by
  have a := (representative_mem (v := v) hz hx).2
  rw [distance, dif_pos a]
  exact a.choose_spec

include hd hs he hp hz h in
theorem compares.distance_add (hx : D X) (hy : D Y)
    (ha : ∀ U : ModuleCat.{0} R, D U → ∀ f g : U →ₗ[R] Y, away S f → away S g →
      ∃ a : Y ≃ₗ[R] Y, S (ModuleCat.of R (f - a.toLinearMap.comp g).range))
    (b : compares D S v X Y d) : distance D S v Y = distance D S v X + d := by
  have hu := (representative_mem (v := v) hz hx).1
  have a := distance_spec (v := v) hz hy
  rw [← compares.sources_eq hd hs he hp h hx hy b] at a
  exact compares.unique hd hs he hp hz h hu hy ha a
    (compares.trans hd hs he hp h hu hx hy (distance_spec hz hx) b)

end BMSZ.AC.Orbit
