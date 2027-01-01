import CombUnipotent.AC.SeedSectors
import CombUnipotent.AC.SeedDeckSign
import CombUnipotent.AC.SeedGenuine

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

/-- The signed metaplectic character is distinct from the ordinary character. -/
theorem metaplectic_distinct (e : ℤ) (he : e % 2 = 1) :
    inverseVacuum (SquareRoot.cover Q₀ .M e) ≠ 1 := by
  exact genuine_distinct (s := SquareRoot.cover Q₀ .M e) (SquareRoot.deck Q₀)
    (metaplectic_sign Q₀ e he) (CompactVacuum.deck_square Q₀)

end BMSZ.AC.PacketDescent.Seed
