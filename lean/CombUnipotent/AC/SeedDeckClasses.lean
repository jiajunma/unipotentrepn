import CombUnipotent.AC.SeedSectors
import CombUnipotent.AC.SeedDeckDistinct
import CombUnipotent.AC.SeedTotal
import CombUnipotent.AC.SeedSheetsInj
import CombUnipotent.AC.SeedSheetsOnto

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

/-- The two actual classes of the zero-dimensional metaplectic cover. -/
theorem metaplectic_classification (e : ℤ) (he : e % 2 = 1) :
    Function.Bijective (classOf ∘ sheetLabel (SquareRoot.cover Q₀ .M e)) := by
  exact Function.Bijective.comp
    (classOf_bijective (s := SquareRoot.cover Q₀ .M e))
    ⟨sheets_injective (s := SquareRoot.cover Q₀ .M e) (metaplectic_distinct Q₀ e he),
      sheets_onto (s := SquareRoot.cover Q₀ .M e)⟩

end BMSZ.AC.PacketDescent.Seed
