import CombUnipotent.AC.SeedSectors

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
open Analysis.SectionTen.Moment.Cycle.Stabilizer
variable [FiniteDimensional ℂ V] [Subsingleton V] (Q₀ : ClassicalSpace V)

/-- Every odd metaplectic vacuum sees the nontrivial deck element. -/
theorem metaplectic_sign (e : ℤ) (he : e % 2 = 1) :
    (SquareRoot.cover Q₀ .M e).vacuum (SquareRoot.deck Q₀) = -1 := by
  exact SquareRoot.genuine (C := Q₀) (k := .M) (e := e) rfl he
    (SquareRoot.deck Q₀) rfl (SquareRoot.deck_nontrivial Q₀)

end BMSZ.AC.PacketDescent.Seed
