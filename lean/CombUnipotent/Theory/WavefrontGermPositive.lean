import CombUnipotent.Theory.WavefrontGermModulus

/-! # The positive normalized modulus on the actual Levi -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  (u : F.Coordinates k)

def delta : Levi u →* ℝ :=
  descendHom u (coverModulus u) (modulus_one u)

theorem delta_apply (l : LeviCover u) :
    delta u ((embed u).rangeRestrict l) = modulus u l :=
  descend_apply u (coverModulus u) (modulus_one u) l

theorem delta_pos (l : Levi u) : 0 < delta u l := by
  have h : delta u l ≠ 0 := isUnit_iff_ne_zero.mp ((Group.isUnit l).map (delta u))
  apply (lt_of_le_of_ne _ h.symm)
  obtain ⟨l,rfl⟩ := (embed u).rangeRestrict_surjective l
  rw [delta_apply]
  exact NNReal.coe_nonneg _

end BMSZ.Theory.WavefrontRow.Incidence.Germs
