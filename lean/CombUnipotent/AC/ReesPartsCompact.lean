import CombUnipotent.Analysis.NativeRallisDeckComplement

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.Orbit BMSZ.Analysis BMSZ.Analysis.SectionTen
open StarExact QuotientDual InductionStep ClassicalGroup.RallisRange
open Moment Moment.Cycle.Stabilizer.FamilyBounds
open scoped Classical

variable {A : ClassicalGroup}

/-- The defining kernel is contained in the native compact subgroup. -/
theorem kernel_mem_compact (g : A.G) (hg : A.native.defining.data.rep g = 1) : g ∈ A.native.K := by
  change A.native.cover.proj g ∈ A.matrix.compact
  have hproj : A.native.cover.proj g = 1 := by
    apply A.matrix.rep.injective
    rw [map_one]
    exact hg
  rw [hproj]
  exact A.matrix.compact.one_mem

end BMSZ.Theory.LeviExtension
