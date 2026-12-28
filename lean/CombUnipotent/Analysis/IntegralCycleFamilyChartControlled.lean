import CombUnipotent.Analysis.IntegralCycleFamilyChartNative

/-! # Target determinant power and overlap in the actual row -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests _root_.BMSZ.Analysis.SectionTen.Moment
open MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open OpenCell OpenCell.Compact OpenCell.Induction
open UniformSpace Cutoff OpenCell.Closure OpenCell.Induction.Packing OpenCell.Kernel
open Diagonal.Forms

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

namespace Family
open Moment.Cycle.Stabilizer.FamilyBounds

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : Family A U R s xs q} {k : Cases s xs}

namespace Chart

variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  {ρ : A.G →* (E →L[ℂ] E)} (u : F.Coordinates k)

set_option maxHeartbeats 1800000 in
/-- In the target section chart the scalar really is the restriction of
the normalized inducing character. The same diagonal splitting gives
compatibility on the overlap on both sides of a separating invariant pairing. -/
theorem controlled {v : MarkedCycle} (hsetup : Setup s xs q)
    (ht : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (hgen : InductionStep.Genuine A.native.defining ρ)
    {V : Type} [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
    {σ : A.G → V →L[ℂ] V} {B : Pairing E V} (hp : QuotientDual.Paired (⇑ρ) σ B)
    (ds : Measure u.frame.native.W.small) [ds.IsHaarMeasure]
    (ψ : u.frame.native.large →* ℂ) (hψ : Continuous ψ)
    (hpow : u.frame.native.forms.CharacterPower u.frame.native.space
      (u.frame.native.splitCoordinates.middle u.frame.native.space u.frame.native.form)
      u.frame.native.diagonal u.frame.native.paper ψ s)
    (hdeck : s = .B → ∀ t : u.frame.native.large, R.native.defining.data.rep t.val = 1 →
      t ≠ 1 → ψ t = -1) :
    (∃ d, Diagonal.Forms.Controlled u.frame.native.Y
      (targetScalar (ψ.comp (smallLift u.frame.native.diagonal))) 1 (⇑ρ) d) ∧
    ∃ d, Diagonal.Forms.Controlled u.frame.native.Y
      (targetScalar (fun x ↦ ((ψ.comp (smallLift u.frame.native.diagonal)) x)⁻¹)) 1 σ d := by
  let p := u.frame.native
  have a := p.splitCoordinates
  have hη : Continuous p.W.small.subtype := continuous_subtypeVal
  let : SecondCountableTopology p.W.small :=
    inferInstanceAs (SecondCountableTopology (p.W.small : Set U.G))
  let dp : Measure p.large := Measure.haar
  have hY := a.stabilizers p.hflag
  have hor := a.isometry p.space p.form
  have hj := a.middle p.space p.form
  have hsize := F.dimensions u.C₀ u.C₂ k hsetup ht (p.flag_rank hsetup ht)
  obtain ⟨hc,hm,_⟩ := a.continuous p.space hj p.diagonal p.form hY
  have hdef := (F.d k).defining u.C₀ u.C₃ (F.phase k)
  have ht' := F.diagonal_type u.C₀ u.C₃ p.forms p.space hj p.paper k p.quaternionic
  obtain ⟨ha,hb,hm'⟩ := F.embeddings u.C₀ u.C₂ k p.diagonal (fun _ ↦ u.frame.injective)
  obtain ⟨he,_,hν⟩ := hpow.restrictions p.forms p.space hor hj p.form p.diagonal a.image
    hsize p.paper ψ hψ ht' hY hdef ha hb hm' u.C₃.cont hc F.cont hm
  have hχ (g : A.G) : ψ (diagonalLift p.diagonal g) = 1 := DFunLike.congr_fun he g
  have hg := F.overlap u.C₀ k p.diagonal ρ ψ hgen
    (fun e t h₀ ↦ hdeck e t ((u.C₃.kernel _).mp h₀))
  have hker := lift_central_kernel (Y := p.Y) p.central
  have : R.dg.IsMulRightInvariant := by rw [← Measure.inv_eq_self R.dg]; infer_instance
  have : U.dg.IsMulRightInvariant := by rw [← Measure.inv_eq_self U.dg]; infer_instance
  have hm' := p.forms.small_modular p.space hor hj p.form hsize R.dk dp R.dg ds U.dg
    p.diagonal a.image u.C₃.cont hdef.finite.isCompact continuous_subtypeVal
    (a.components p.space p.form) hY hker F.cont hη p.small_ker p.paper
  have hinv (g : A.G) (x : E) (y : V) : B (ρ g x) (σ g y) = B x y := by
    rw [hp.adjoint]
    change B ((ρ g⁻¹ * ρ g) x) y = _
    rw [← map_mul,inv_mul_cancel,map_one]
    rfl
  constructor
  · refine ⟨_,p.forms.controlled p.space hj u.C₃.cont F.cont hη hν ?_ hψ hχ hg⟩
    intro t
    rw [p.forms.induce_apply p.space hj p.diagonal p.paper,targetScalar,hm']
    rfl
  · refine ⟨_,p.forms.controlled p.space hj u.C₃.cont F.cont hη
      (hν.reciprocal p.forms p.space hj p.diagonal) ?_ (hψ.comp continuous_inv) ?_
      (hg.dual B hinv (fun _ _ ↦ hp.ext))⟩
    · intro t
      rw [p.forms.induce_apply p.space hj p.diagonal p.paper,targetScalar,hm',reciprocal_apply]
      rfl
    · intro g
      rw [reciprocal_apply,hχ,inv_one]
      rfl

end Chart

end Family
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
