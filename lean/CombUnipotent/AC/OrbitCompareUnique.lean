import CombUnipotent.AC.OrbitElementary
import CombUnipotent.AC.OrbitScalarIndex
import CombUnipotent.AC.OrbitSpanComposition

/-! # The difference of two indices and the choice of comparison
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

include hd hs he hp hz h in
/-- Comparison is unique as soon as any two maps to the right endpoint
agree on the open set up to a global automorphism of that endpoint. -/
theorem compares.unique (hx : D X) (hy : D Y)
    (ha : ∀ U : ModuleCat.{0} R, D U → ∀ f g : U →ₗ[R] Y, away S f → away S g →
      ∃ a : Y ≃ₗ[R] Y, S (ModuleCat.of R (f - a.toLinearMap.comp g).range))
    (b : compares D S v X Y d) (c : compares D S v X Y e) : d = e := by
  obtain ⟨U, hu, f, g, hf, hg, eq⟩ := compares.trans hd hs he hp h hy hx hy b.symm c
  obtain ⟨a, hi⟩ := ha U hu f g hf hg
  have ee := same_index_after hd hs he hz h hu hy f g hf hg a hi
  rw [ee, sub_self, neg_add_eq_zero] at eq
  exact eq

end BMSZ.AC.Orbit
