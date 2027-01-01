import CombUnipotent.AC.SeedSectors
import CombUnipotent.AC.SeedExactly
import CombUnipotent.AC.SeedSelfDual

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

/-- The unique genuine class at exactly the zero ideal. -/
theorem unique_genuine_iff (e : ℤ) (he : e % 2 = 1)
    (I : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ (matrixLie Q₀))) :
    (∃! _u : PacketClass I (fun g => (SquareRoot.cover Q₀ .M e).vacuum g)
      (SquareRoot.cover Q₀ .M e), True) ↔ I = ⊥ := by
  rw [unique_iff]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, Or.inr ?_⟩
    exact (inverse_eq_vacuum (s := SquareRoot.cover Q₀ .M e)
      (CompactVacuum.odd_cover Q₀ .M e (fun _ => he))).symm

end BMSZ.AC.PacketDescent.Seed
