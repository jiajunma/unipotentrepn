import CombUnipotent.Analysis.NativeRallisBlockModular
import CombUnipotent.Analysis.NativeRallisBlockFirst

/-! # Bounds and weak derivatives for the two scalar models -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Directional.OnBlocks
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.BlockRow Diagonal.Forms Analysis.RootDensity
open Analysis.OpenCell.Kernel Analysis.Positive MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv BlockPlane.locally_small BlockPlane.locally_large

variable {AG UG RG : ClassicalGroup} {s : Kind}
  {Z : BlockRow AG UG RG s}
  {u : Z.Coordinates} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections RG}

namespace SiegelCharacter
variable {ν : ℝ} (c : SiegelCharacter u ψ ν)

include c in
theorem bounds :
    ScalarBound u (targetScalar (ψ.comp (smallLift u.frame.native.diagonal))) ∧
      ScalarBound u (targetScalar fun x ↦ ((ψ.comp (smallLift u.frame.native.diagonal)) x)⁻¹) := by
  let p := u.frame.native
  have hj := p.splitCoordinates.middle p.space p.form
  refine ⟨induced_bound u c.continuous c.exponent,?_⟩
  have hc := induced_bound u (ψ := reciprocal ψ)
    (c.continuous.comp continuous_inv) (c.exponent.reciprocal p.forms p.space hj p.diagonal)
  have hq : ⇑((reciprocal ψ).comp (smallLift p.diagonal)) =
      (fun x ↦ ((ψ.comp (smallLift p.diagonal)) x)⁻¹) :=
    funext fun _ ↦ reciprocal_apply _ _
  rwa [hq] at hc

include c in
theorem derivatives (S : ScalarSection u ψ L) (T : ScalarSection u (reciprocal ψ) L') :
    WeakOn L.τ {d | Direction d} ∧ WeakOn L'.τ {d | Direction d} := by
  obtain ⟨m⟩ := native_multiplication u
  exact ⟨(induced_first S m c.continuous).weak,
    (induced_first T m (c.continuous.comp continuous_inv)).weak⟩

end SiegelCharacter

end BMSZ.Theory.GoodIntegral.Directional.OnBlocks
