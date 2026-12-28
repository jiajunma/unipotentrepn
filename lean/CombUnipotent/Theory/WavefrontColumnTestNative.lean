import CombUnipotent.Theory.WavefrontColumnTestBlend
import CombUnipotent.Theory.WavefrontColumnTestWeight

/-! # Smooth averaging on the actual group and restriction to its Levi -/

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

include u in
theorem native_convention (D : ClassicalTests U.G) : TestConvention U.dk D.space := by
  let p := u.frame.native
  have a := p.splitCoordinates
  have hj := a.middle p.space p.form
  obtain ⟨z,hz,⟨hc⟩⟩ := p.forms.target_chart p.space hj p.form p.diagonal a.image
    u.C₃.cont F.cont (u.C₂.finite (F.phase k).target)
  exact ClassicalTests.convention hz hc u.C₂.cont U.dk D

theorem native_average {P : Type} [TopologicalSpace P] [MeasurableSpace P]
    [OpensMeasurableSpace P] [CompactSpace P] (dp : Measure P) [IsFiniteMeasure dp]
    {f : U.G → ℂ} (hf : Jets f) {a b : P → U.G} (ha : Continuous a) (hb : Continuous b) :
    Jets (fun l : Levi u ↦ ∫ p, f (a p * l.val * b p) ∂dp) := by
  let p := u.frame.native
  have a := p.splitCoordinates
  have hj := a.middle p.space p.form
  obtain ⟨z,hz,⟨hc⟩⟩ := p.forms.target_chart p.space hj p.form p.diagonal a.image
    u.C₃.cont F.cont (u.C₂.finite (F.phase k).target)
  have hs := Jets.average hz hc u.C₂.cont dp hf
    (continuous_const (y := (1 : ℂ))) ha hb
  have hr := hs.restrict (i := (Levi u).subtype) continuous_subtypeVal
  simpa only [Function.comp_def,Subgroup.subtype_apply,one_mul] using hr

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
