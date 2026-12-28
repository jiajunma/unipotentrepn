import CombUnipotent.Theory.GoodIntegralJetWords

/-! # Polynomial control on both native source averages -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace Directional

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity

attribute [local instance] ClassicalGroup.dk_compact

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  (u : F.Coordinates k)

open Analysis.OpenCell.Kernel Analysis.Positive
open scoped InnerProductSpace
attribute [local instance] dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

def ScalarBound (θ : u.frame.native.W.small → ℂ) :=
  Continuous θ ∧ Packing.Polynomial (NativeCoordinates.action u.second.e)
    u.frame.native.W.small.subtype θ

theorem model_proper : IsProperMap (graph (NativeCoordinates.action u.second.e)) := by
  let p := u.frame.native
  have a := p.splitCoordinates
  have hj := a.middle p.space p.form
  have hY := a.stabilizers p.hflag
  obtain ⟨ha,_,_⟩ := a.continuous p.space hj p.diagonal p.form hY
  exact (p.forms.heights p.space hj p.form p.diagonal a.image hY
    u.C₃.cont ha F.cont continuous_subtypeVal (u.C₂.finite (F.phase k).target).isCompact).2

theorem induced_bound {ψ : u.frame.native.large →* ℂ} {r : ℝ}
    (hc : Continuous ψ) (h : u.frame.native.forms.HasExponent u.frame.native.space
      (u.frame.native.splitCoordinates.middle u.frame.native.space u.frame.native.form)
      u.frame.native.diagonal u.frame.native.paper ψ r) :
    ScalarBound u (targetScalar (ψ.comp (smallLift u.frame.native.diagonal))) := by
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
    a.image u.C₃.cont (u.C₃.finite (F.phase k).large).isCompact continuous_subtypeVal
    (a.components p.space p.form) hY hker F.cont hη p.small_ker p.paper
  have he : targetScalar (ψ.comp (smallLift p.diagonal)) =
      ⇑(p.forms.smallInduce p.space hj p.diagonal ψ) := by
    funext s
    change _ = p.forms.induce p.space hj p.diagonal ψ (smallLift p.diagonal s)
    rw [p.forms.induce_apply p.space hj p.diagonal p.paper,targetScalar,hm]
    rfl
  rw [he]
  exact ⟨p.forms.small_continuous p.space hj p.diagonal ψ u.C₃.cont F.cont hη hc,
    p.Y.polynomial (h.small p.forms p.space hj p.diagonal)⟩

theorem scalar_bounds {ψ : u.frame.native.large →* ℂ} (h : u.frame.native.Natural ψ) :
    ScalarBound u (targetScalar (ψ.comp (smallLift u.frame.native.diagonal))) ∧
      ScalarBound u (targetScalar fun x ↦ ((ψ.comp (smallLift u.frame.native.diagonal)) x)⁻¹) := by
  let p := u.frame.native
  have hj := p.splitCoordinates.middle p.space p.form
  have he := h.power.exponent p.forms p.space hj p.diagonal p.paper ψ
  refine ⟨induced_bound u h.continuous he,?_⟩
  have hc := induced_bound u (ψ := reciprocal ψ)
    (h.continuous.comp continuous_inv) (he.reciprocal p.forms p.space hj p.diagonal)
  have hq : ⇑((reciprocal ψ).comp (smallLift p.diagonal)) =
      (fun x ↦ ((ψ.comp (smallLift p.diagonal)) x)⁻¹) :=
    funext fun _ ↦ reciprocal_apply _ _
  rwa [hq] at hc

end Directional

end BMSZ.Theory.GoodIntegral
