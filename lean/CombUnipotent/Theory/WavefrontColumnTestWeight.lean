import CombUnipotent.Theory.WavefrontColumnTestSpace
import CombUnipotent.Theory.WavefrontColumnDelta

/-! # The half modulus is smooth before any choice of test functions -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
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

theorem delta_continuous_native : Continuous (delta u) := by
  have hd : Continuous (embed u).rangeRestrict := by
    apply Continuous.subtype_mk
    exact (u.frame.continuous.comp continuous_fst).mul (continuous_subtypeVal.comp continuous_snd)
  let : LocallyCompactSpace (Levi u) := (levi_isClosed u).locallyCompactSpace
  let : LocallyCompactSpace u.frame.native.W.levi := (block_closed u).locallyCompactSpace
  let : SecondCountableTopology u.frame.native.W.levi :=
    inferInstanceAs (SecondCountableTopology (u.frame.native.W.levi : Set U.G))
  have hq := ((embed u).rangeRestrict.isOpenMap_of_sigmaCompact
    (embed u).rangeRestrict_surjective hd).isQuotientMap hd (embed u).rangeRestrict_surjective
  let S := u.frame.native.W.small
  let : SecondCountableTopology S := inferInstanceAs (SecondCountableTopology (S : Set U.G))
  let ds : Measure S := Measure.haar
  have hc : Continuous (fun z : LeviCover u ↦ includeBlock u z.2) :=
    (continuous_subtypeVal.comp continuous_snd).subtype_mk _
  apply hq.continuous_iff.mpr
  simp only [Function.comp_def,delta_apply]
  exact (ANCoordinates.modular_continuous ds).comp hc

theorem half_modulus_jets : Jets (fun l ↦ (Real.sqrt (delta u l) : ℂ)) := by
  let w : Levi u →* ℂ :=
    { toFun := fun l ↦ Real.sqrt (delta u l)
      map_one' := by simp
      map_mul' := fun l m ↦ by rw [map_mul,Real.sqrt_mul (delta_pos u l).le,Complex.ofReal_mul] }
  have hc : Continuous w :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (delta_continuous_native u))
  exact Jets.character hc

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
