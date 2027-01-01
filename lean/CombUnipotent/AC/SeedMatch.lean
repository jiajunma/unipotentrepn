import CombUnipotent.AC.SeedLine
import CombUnipotent.AC.SeedLineAction
import CombUnipotent.AC.SeedCyclic
import CombUnipotent.AC.SeedLie

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable [Subsingleton V]

/-- A nonzero character vector in a simple pair determines its isomorphism class. -/
theorem same_of_eigenvector (M : Pair s) (hm : M.action.Irreducible)
    (a : Label s) (x : M.E) (hne : x ≠ 0) (hx : ∀ g : G, M.action.K g x = a.val g • x) :
    Same (line a) M := by
  have hf : Function.Bijective (LinearMap.toSpanSingleton ℂ M.E x) := by
    constructor
    · exact smul_left_injective ℂ hne
    · intro y
      obtain ⟨c, hc⟩ := eigen_surjective M hm a x hne hx y
      exact ⟨c, hc⟩
  let e₀ : ℂ ≃ₗ[ℂ] M.E :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ M.E x) hf
  refine ⟨e₀, ?_⟩
  refine { compact := ?_, lie := ?_ }
  · intro g z
    change e₀ ((line a).action.K g (show ℂ from z)) =
      M.action.K g (e₀ (show ℂ from z))
    rw [line_action a g (show ℂ from z)]
    change (a.val g * (show ℂ from z)) • x =
      M.action.K g ((show ℂ from z) • x)
    rw [map_smul, hx, mul_smul]
    exact smul_comm (a.val g) (show ℂ from z) x
  · intro b z
    simp [lie_zero (line a), lie_zero M]

end BMSZ.AC.PacketDescent.Seed
