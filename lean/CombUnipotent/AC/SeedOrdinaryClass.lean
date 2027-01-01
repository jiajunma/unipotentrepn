import CombUnipotent.AC.SeedSectors
import CombUnipotent.AC.SeedOrdinaryLabel
import CombUnipotent.AC.SeedTotal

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

/-- The unique class for the linear classical cover. -/
theorem ordinary_classification (k : Analysis.Kind) (e : ℤ) (hk : k ≠ .M)
    (p : Sectors (SquareRoot.cover Q₀ k e)) :
    p = classOf (ordinary (SquareRoot.cover Q₀ k e)) := by
  obtain ⟨a, ha⟩ := (classOf_bijective (s := SquareRoot.cover Q₀ k e)).2 p
  rw [ordinary_label Q₀ k e hk a] at ha
  exact ha.symm

end BMSZ.AC.PacketDescent.Seed
