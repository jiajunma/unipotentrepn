import CombUnipotent.Theory.WavefrontGermBlockClosed

/-! # Continuity of the normalized block character -/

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

set_option maxHeartbeats 1800000 in
theorem block_continuous (ψ : u.frame.native.large →* ℂ)
    (hψ : u.frame.native.Natural ψ) : Continuous (smallCharacter u ψ) := by
  let p := u.frame.native
  have a := p.splitCoordinates
  have hη : Continuous p.W.small.subtype := continuous_subtypeVal
  let : SecondCountableTopology p.W.small :=
    inferInstanceAs (SecondCountableTopology (p.W.small : Set U.G))
  let dp : Measure p.large := Measure.haar
  let ds : Measure p.W.small := Measure.haar
  have hY := a.stabilizers p.hflag
  have hor := a.isometry p.space p.form
  have hj := a.middle p.space p.form
  have hker := lift_central_kernel (Y := p.Y) p.central
  have : R.dg.IsMulRightInvariant := by rw [← Measure.inv_eq_self R.dg];infer_instance
  have : U.dg.IsMulRightInvariant := by rw [← Measure.inv_eq_self U.dg];infer_instance
  have hm := p.forms.small_modular p.space hor hj p.form p.size R.dk dp R.dg ds U.dg p.diagonal
    a.image u.C₃.cont (u.C₃.finite (F.phase k).large).isCompact continuous_subtypeVal
    (a.components p.space p.form) hY hker F.cont hη p.small_ker p.paper
  have he : smallCharacter u ψ = ⇑(p.forms.smallInduce p.space hj p.diagonal ψ) := by
    funext s
    change _ = p.forms.induce p.space hj p.diagonal ψ (smallLift p.diagonal s)
    rw [p.forms.induce_apply p.space hj p.diagonal p.paper,smallCharacter,targetScalar,hm]
    rfl
  rw [he]
  exact p.forms.small_continuous p.space hj p.diagonal ψ u.C₃.cont F.cont hη hψ.continuous

end BMSZ.Theory.WavefrontRow.Incidence.Germs
