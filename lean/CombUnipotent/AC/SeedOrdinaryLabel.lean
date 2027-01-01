import CombUnipotent.AC.SeedSectors
import CombUnipotent.AC.SeedOneLabel
import CombUnipotent.AC.SeedPolynomial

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

/-- The ordinary classical group gives just one label at the seed. -/
theorem ordinary_label (k : Analysis.Kind) (e : ℤ) (hk : k ≠ .M) (a : Label (SquareRoot.cover Q₀ k e)) : a = ordinary (SquareRoot.cover Q₀ k e) := by
  exact only_ordinary (s := SquareRoot.cover Q₀ k e)
    (ordinary_vacuum (s := SquareRoot.cover Q₀ k e)
      (CompactVacuum.linear_vacuum Q₀ k e hk)) a

end BMSZ.AC.PacketDescent.Seed
