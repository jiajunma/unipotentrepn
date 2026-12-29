import CombUnipotent.Analysis.NativeRallisExponent

/-!
# Both transformation laws and the metaplectic overlap

The scalar on the small parabolic is the restriction with its half
modulus. The quadratic factor on the diagonal is the same for both
members of the pair.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms Analysis.RootDensity
open Analysis.OpenCell.Kernel Analysis.Positive MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {AG UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {Z : Family AG UG RG s xs q} {k : Cases s xs}
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]

open Symplectic QuotientDual
variable {u : Z.Coordinates k} {ψ : u.frame.native.large →* ℂ}
namespace SiegelCharacter

variable {ν : ℝ} (c : SiegelCharacter u ψ ν)
  {π : AG.G →* (E →L[ℂ] E)} {σ : AG.G →* (H →L[ℂ] H)} {B : Pairing E H}
  (r : SmoothPair AG π σ B)

include r in
set_option maxHeartbeats 1800000 in
theorem controlled (ds : Measure u.frame.native.W.small) [ds.IsHaarMeasure] :
    (∃ d, Diagonal.Forms.Controlled u.frame.native.Y
      (targetScalar (ψ.comp (smallLift u.frame.native.diagonal))) c.diagonal.val (⇑π) d) ∧
    ∃ d, Diagonal.Forms.Controlled u.frame.native.Y
      (targetScalar (fun t ↦ ((ψ.comp (smallLift u.frame.native.diagonal)) t)⁻¹))
      c.diagonal.val (⇑σ) d := by
  let p := u.frame.native
  let a := p.splitCoordinates
  have hη : Continuous p.W.small.subtype := continuous_subtypeVal
  let : SecondCountableTopology p.W.small :=
    inferInstanceAs (SecondCountableTopology (p.W.small : Set UG.G))
  let dp : Measure p.large := Measure.haar
  have hY := a.stabilizers p.hflag
  have hor := a.isometry p.space p.form
  have hj := a.middle p.space p.form
  have hdef := (Z.d k).defining u.C₀ u.C₃ (Z.phase k)
  have hχ (g : AG.G) : ψ (diagonalLift p.diagonal g) = c.diagonal.val g := rfl
  have hg := Z.overlap u.C₀ k p.diagonal π ψ r.genuine
    (fun e t h₀ ↦ c.genuine e t ((u.C₃.kernel _).mp h₀))
  have hker := lift_central_kernel (Y := p.Y) p.central
  have : RG.dg.IsMulRightInvariant := by rw [← Measure.inv_eq_self RG.dg]; infer_instance
  have : UG.dg.IsMulRightInvariant := by rw [← Measure.inv_eq_self UG.dg]; infer_instance
  have hm := p.forms.small_modular p.space hor hj p.form p.size RG.dk dp RG.dg ds UG.dg
    p.diagonal a.image u.C₃.cont hdef.finite.isCompact continuous_subtypeVal
    (a.components p.space p.form) hY hker Z.cont hη p.small_ker p.paper
  constructor
  · refine ⟨_,p.forms.controlled p.space hj u.C₃.cont Z.cont hη c.exponent ?_
      c.continuous hχ hg⟩
    intro t
    rw [p.forms.induce_apply p.space hj p.diagonal p.paper,targetScalar,hm]
    rfl
  · refine ⟨_,p.forms.controlled_dual p.space hj u.C₃.cont Z.cont hη c.exponent ?_
      c.continuous hχ (quadratic u ψ) hg B r.invariant r.form r.dense r.dualInjective⟩
    intro t
    rw [p.forms.induce_apply p.space hj p.diagonal p.paper,targetScalar,hm,reciprocal_apply]
    rfl

end SiegelCharacter

end BMSZ.Theory.GoodIntegral.Directional
