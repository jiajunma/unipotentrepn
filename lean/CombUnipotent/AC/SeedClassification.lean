import CombUnipotent.AC.SeedLine
import CombUnipotent.AC.SeedEigen
import CombUnipotent.AC.SeedMatch
import CombUnipotent.AC.SeedInjective

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable [Subsingleton V]

/-- Classification of the simple algebraic pairs on a zero-dimensional space. -/
theorem classification (M : Pair s) (hm : M.action.Irreducible) :
    ∃! a : Label s, Same (line a) M := by
  obtain ⟨a, x, hx0, hx⟩ := exists_eigenvector M hm.1
  have hsa : Same (line a) M := same_of_eigenvector M hm a x hx0 hx
  refine ⟨a, hsa, ?_⟩
  intro b hb
  exact (line_same_iff b a).mp (same_trans hb (same_symm hsa))

end BMSZ.AC.PacketDescent.Seed
