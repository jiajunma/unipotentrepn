import CombUnipotent.Theory.WavefrontGermSourceIntegral

/-! # The chosen section convolution in the compact picture -/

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

variable (d : TraceTests u) (μ : ProductMeasure u d)

variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
    (π : A.G →* (E →L[ℂ] E)) (ψ : u.frame.native.large →* ℂ)
    (hπ : InductionStep.Genuine A.native.defining π)
    (hψ : u.frame.native.Natural ψ)
    {Y : Sections U} (V : VectorSection u ψ π Y)

theorem target_integral (f : d.target.test) (y : Y.X) (k : U.native.K)
    (L : E →L[ℂ] ℂ) :
    (∫ g, f.val g * L (V.ev k.val (Y.τ g y)) ∂U.dg) =
      ∫ t : U.native.K, smoothKernel u d μ π ψ hπ hψ f k t (V.ev t.val y) L ∂U.dk := by
  let F (g : U.G) := f.val (k.val⁻¹ * g) * L (V.ev g y)
  have hv : Continuous (fun g ↦ L (V.ev g y)) := (V.normalized y).smooth L 0
  have hc : Continuous F :=
    ((d.cont f).comp (continuous_const.mul continuous_id)).mul hv
  have hs : HasCompactSupport F := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((d.compact f).isCompact.image (continuous_const.mul continuous_id :
        Continuous (fun g : U.G ↦ k.val*g)))
    intro g hg
    exact ⟨_,subset_tsupport f.val (left_ne_zero_of_mul hg),mul_inv_cancel_left _ _⟩
  calc
    _ = (∫ g, F (k.val*g) ∂U.dg) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun g ↦ by simp only [V.right,F,inv_mul_cancel_left]
    _ = (∫ g, F g ∂U.dg) := integral_mul_left_eq_self F _
    _ = _ := by
      rw [μ.decompose F hc hs]
      apply integral_congr_ae
      refine Eventually.of_forall fun t ↦ ?_
      unfold smoothKernel
      apply integral_congr_ae
      refine Eventually.of_forall fun l ↦ ?_
      apply integral_congr_ae
      refine Eventually.of_forall fun n ↦ ?_
      have h := covariant u π ψ hπ hψ (V.normalized y) l n t.val
      dsimp only [F,weighted]
      erw [h,map_smul,smul_eq_mul]
      simp only [mul_assoc]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
