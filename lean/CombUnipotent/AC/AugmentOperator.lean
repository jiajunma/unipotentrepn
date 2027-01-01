import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.AugmentEigenspace

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- Each compact operator is a scalar on the entire simple module. -/
theorem scalar_operator (M : Pair s) (hf : FiniteDimensional ℂ M.E) (hm : CompactSimple M)
    (hc : Commuting M) (g : G) : ∃ z : ℂ, ∀ x : M.E, M.action.K g x = z • x := by
  letI : FiniteDimensional ℂ M.E := hf
  letI : Nontrivial M.E := hm.1
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue (K := ℂ) (M.action.K g)
  have hne : (M.action.K g).eigenspace z ≠ ⊥ :=
    (Module.End.hasEigenvalue_iff).mp hz
  have htop : (M.action.K g).eigenspace z = ⊤ := by
    rcases hm.2 _ (eigenspace_stable M hc g z) with h | h
    · exact (hne h).elim
    · exact h
  refine ⟨z, fun x => ?_⟩
  apply (Module.End.mem_eigenspace_iff).mp
  rw [htop]
  exact Submodule.mem_top

end BMSZ.AC.PacketDescent.Augmentation
