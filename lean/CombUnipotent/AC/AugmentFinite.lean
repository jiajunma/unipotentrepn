import CombUnipotent.AC.AugmentObjects

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- A finite Lie generating set spans the carrier when the action is zero. -/
theorem finite_of_generated (M : Pair s) (hz : M.action.D = 0) (hg : Generated M) : FiniteDimensional ℂ M.E := by
  classical
  rcases hg with ⟨S, hS⟩
  have hU : Submodule.span ℂ (↑S : Set M.E) = ⊤ := by
    apply hS
    · intro x hx
      exact Submodule.subset_span (by simpa using hx)
    · intro a x hx
      simp [hz]
  exact Module.finite_def.mpr ⟨S, hU⟩

end BMSZ.AC.PacketDescent.Augmentation
