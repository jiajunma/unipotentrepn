import CombUnipotent.Theory.WavefrontGermClosedLift

/-! # Matrix closedness for the actual radical and its lifted copy -/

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

theorem upper_closed : IsClosed (u.frame.native.W.upper : Set U.G) := by
  let W := u.frame.native.W
  let B := NativeCoordinates.action u.second.e
  let T : Set u.second.Y := LinearMap.range W.l.toLinearMap
  have e : (W.upper : Set U.G) =
      (⋂ z, {g | B g (W.l z) = W.l z}) ∩
      (⋂ v, {g | B g (W.j v) - W.j v ∈ T}) := by
    ext g
    constructor
    · intro hg
      refine ⟨Set.mem_iInter.mpr (W.fixed hg),Set.mem_iInter.mpr ?_⟩
      intro v
      obtain ⟨z,hz⟩ := W.shift hg v
      exact ⟨z,by change W.l z = B g (W.j v) - W.j v;rw [hz,add_sub_cancel_left]⟩
    rintro ⟨hl,hj⟩
    have hl' : ∀ z, B g (W.l z) = W.l z := Set.mem_iInter.mp hl
    refine ⟨⟨(show W.Stable g from fun z ↦ ⟨z,hl' z⟩),fun v ↦ ?_⟩,hl'⟩
    obtain ⟨z,hz⟩ := Set.mem_iInter.mp hj v
    change W.l z = B g (W.j v) - W.j v at hz
    exact ⟨z,by rw [hz,add_sub_cancel]⟩
  have hT : IsClosed T := (LinearMap.range W.l.toLinearMap).isClosed_of_finiteDimensional
  have hB : Continuous B := u.C₂.cont
  rw [e]
  exact (isClosed_iInter fun z ↦ isClosed_eq (hB.clm_apply continuous_const) continuous_const).inter
    (isClosed_iInter fun v ↦ hT.preimage ((hB.clm_apply continuous_const).sub continuous_const))

theorem radical_closed : IsClosed (u.frame.native.par.N : Set U.G) :=
  closed_lift u.frame.native.W.data (upper_closed u)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
