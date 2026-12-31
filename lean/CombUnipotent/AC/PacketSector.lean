import CombUnipotent.AC.PacketObjects

noncomputable section
namespace BMSZ.AC.PacketDescent
open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open Construction DualPart
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable {M N P : Pair s}
variable {I : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ (matrixLie Q))}
  {χ : G → ℂ}

/-- Transport the kernel action across a pair isomorphism. -/
theorem sector_of_same (h : Same M N) (hm : Sector χ M) : Sector χ N := by
  rcases h with ⟨e, he⟩
  intro g hg y
  obtain ⟨x, rfl⟩ := e.surjective y
  calc
    N.action.K g (e x) = e (M.action.K g x) := (he.compact g x).symm
    _ = e (χ g • x) := by rw [hm g hg x]
    _ = χ g • e x := by simp

end BMSZ.AC.PacketDescent
