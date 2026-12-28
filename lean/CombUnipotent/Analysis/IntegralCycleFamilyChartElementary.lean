import CombUnipotent.Analysis.OpenCellCompactElementary
import CombUnipotent.Analysis.IntegralCycleFamilyChartControlled

/-! # Elementary translates for the two parabolic section models -/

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
variable {E V W : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [PolynormableSpace ℂ E]
  [PolynormableSpace ℂ V] [FirstCountableTopology V] [CompleteSpace V] [T2Space V]
  {ρ : A.G → E →L[ℂ] E} {M : Induction.Model U.G U.G V W 1 ρ}
  {K : Picture M U.native.K} (u : F.Coordinates k) {ds : Measure u.frame.native.W.small}
  [ds.IsHaarMeasure] {θ : u.frame.native.W.small → ℂ}
  {I J₀ I₀ X₀ Y₀ T : Type}
  [TopologicalSpace X₀] [CompactSpace X₀] [TopologicalSpace Y₀] [T2Space Y₀]
  [NormedAddCommGroup T] [NormedSpace ℝ T] {r₀ : J₀ → T → U.G}
  {V₀ Z₁ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
  {pr : U.G → Y₀} {C : Bundle pr I V₀}
  {F₀ : Type} [AddCommGroup F₀] [Module ℂ F₀] [UniformSpace F₀] [IsUniformAddGroup F₀]
  [ContinuousSMul ℂ F₀] [CompleteSpace F₀] [FirstCountableTopology F₀]

set_option maxHeartbeats 1500000 in
theorem elementary (L : TargetSections K u.frame.native.Y ds θ r₀ C F₀ I₀ X₀ Z₁)
    (hpr : Continuous pr) {d : ℝ} (hc : Diagonal.Forms.Controlled u.frame.native.Y θ 1 ρ d)
    (hρ : ∀ x, Continuous fun g ↦ ρ g x)
    (hσ : WeakOn M.L {g | Direction g}) : M.PureContinuous := by
  let p := u.frame.native
  let : SecondCountableTopology p.W.small :=
    inferInstanceAs (SecondCountableTopology (p.W.small : Set U.G))
  have a := p.splitCoordinates
  have hj := a.middle p.space p.form
  have hY := a.stabilizers p.hflag
  obtain ⟨ha,hb,_⟩ := a.continuous p.space hj p.diagonal p.form hY
  obtain ⟨_,hB⟩ := p.forms.heights p.space hj p.form p.diagonal a.image hY
    u.C₃.cont ha F.cont continuous_subtypeVal (u.C₂.finite (F.phase k).target).isCompact
  exact (L.matrix hc).elementary hB continuous_subtypeVal p.small_ker hb hpr
    (show Continuous (1 : A.G →* ℂ) from continuous_const) hρ (target u hσ)

end Chart

end Family
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
