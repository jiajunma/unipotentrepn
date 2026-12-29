import CombUnipotent.AC.OrbitOpenIndex
import CombUnipotent.AC.OrbitSmallQuotient
import CombUnipotent.AC.OrbitZero
import CombUnipotent.AC.OrbitIsomorphism

/-! # Comparison by two maps invertible along one orbit
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R] {G : Type*} [AddCommGroup G] {v : ModuleCat.{0} R → G}
    {D S : ModuleCat.{0} R → Prop} {X Y Z : ModuleCat.{0} R} {d e : G}

/-- A span from a common module, labelled by the difference of the indices
of its right and left maps. Only the common module is quantified here. -/
def compares (D S : ModuleCat.{0} R → Prop) (v : ModuleCat.{0} R → G)
    (X Y : ModuleCat.{0} R) (d : G) : Prop :=
  ∃ U : ModuleCat.{0} R, D U ∧
    ∃ (f : U →ₗ[R] X) (g : U →ₗ[R] Y), away S f ∧ away S g ∧ d = index v g - index v f

theorem compares.symm (a : compares D S v X Y d) : compares D S v Y X (-d) := by
  obtain ⟨U, hu, f, g, hf, hg, rfl⟩ := a
  exact ⟨U, hu, g, f, hg, hf, neg_sub _ _⟩

theorem compares.of_map (h : additive S v) (hz : ∀ W : ModuleCat.{0} R, Subsingleton W → S W)
    (hx : D X) (f : X →ₗ[R] Y) (hf : away S f) :
    compares D S v X Y (index v f) := by
  let a := LinearEquiv.refl R X
  refine ⟨X, hx, a.toLinearMap, f, away_iso hz a, hf, ?_⟩
  rw [index_equivalence (value_trivial hz h), sub_zero]

end BMSZ.AC.Orbit
