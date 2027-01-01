import CombUnipotent.AC.AugmentObjects

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- Every finite-dimensional carrier is generated under the Lie action. -/
theorem generated_of_finite (M : Pair s) (hf : FiniteDimensional ℂ M.E) : Generated M := by
  rcases (Module.finite_def.mp hf) with ⟨S, hS⟩
  refine ⟨S, ?_⟩
  intro U hU _
  apply top_unique
  rw [← hS]
  apply Submodule.span_le.mpr
  intro x hx
  exact hU x (by simpa using hx)

end BMSZ.AC.PacketDescent.Augmentation
