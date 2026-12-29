import CombUnipotent.Analysis.NativeRallisBlockModular

/-! # The small scalar is invariant under the diagonal action -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace Directional.OnBlocks

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.BlockRow Diagonal.Forms
open Analysis.RootDensity

attribute [local instance] ClassicalGroup.dk_compact

variable {A U R : ClassicalGroup} {s : Kind}
  {F : BlockRow A U R s}
  (u : F.Coordinates)

open Analysis.OpenCell.Kernel Analysis.Positive
open scoped InnerProductSpace ContDiff
attribute [local instance] dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv BlockPlane.locally_small BlockPlane.locally_large

namespace VectorSections
open Directional.VectorGraph

theorem preserved (ψ : u.frame.native.large →* ℂ) :
    Preserves u.frame.embedding u.frame.native.W.small
      (targetScalar (ψ.comp (smallLift u.frame.native.diagonal))) := by
  let p := u.frame.native
  have a := p.splitCoordinates
  have hj := a.middle p.space p.form
  have hY := a.stabilizers p.hflag
  have hor := a.isometry p.space p.form
  have hη : Continuous p.W.small.subtype := continuous_subtypeVal
  let : SecondCountableTopology p.W.small :=
    inferInstanceAs (SecondCountableTopology (p.W.small : Set U.G))
  let dp : Measure p.large := Measure.haar
  let ds : Measure p.W.small := Measure.haar
  have hker := lift_central_kernel (Y := p.Y) p.central
  have : R.dg.IsMulRightInvariant := by rw [← Measure.inv_eq_self R.dg]; infer_instance
  have : U.dg.IsMulRightInvariant := by rw [← Measure.inv_eq_self U.dg]; infer_instance
  have hm := p.forms.small_modular p.space hor hj p.form p.size R.dk dp R.dg ds U.dg p.diagonal
    a.image u.C₃.cont (u.C₃.finite F.phase.large).isCompact continuous_subtypeVal
    (a.components p.space p.form) hY hker F.cont hη p.small_ker p.paper
  have he : targetScalar (ψ.comp (smallLift p.diagonal)) =
      ⇑(p.forms.smallInduce p.space hj p.diagonal ψ) := by
    funext s
    change _ = p.forms.induce p.space hj p.diagonal ψ (smallLift p.diagonal s)
    rw [p.forms.induce_apply p.space hj p.diagonal p.paper,targetScalar,hm]
    rfl
  rw [he]
  exact diagonal_character p.diagonal.diagonal p.diagonal.small p.diagonal.commute
    (p.forms.induce p.space hj p.diagonal ψ)

theorem preserved_dual (ψ : u.frame.native.large →* ℂ) :
    Preserves u.frame.embedding u.frame.native.W.small
      (targetScalar (fun x ↦ ((ψ.comp (smallLift u.frame.native.diagonal)) x)⁻¹)) := by
  have h := preserved u (reciprocal ψ)
  have he : ⇑((reciprocal ψ).comp (smallLift u.frame.native.diagonal)) =
      (fun x ↦ ((ψ.comp (smallLift u.frame.native.diagonal)) x)⁻¹) :=
    funext fun _ ↦ reciprocal_apply _ _
  rwa [he] at h

end VectorSections
end Directional.OnBlocks

end BMSZ.Theory.GoodIntegral
