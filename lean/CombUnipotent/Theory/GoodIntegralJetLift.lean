import CombUnipotent.Theory.GoodIntegralJetMatrix

/-! # The matrix lift gives weakly smooth values in every bundle patch -/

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
open scoped InnerProductSpace ContDiff
attribute [local instance] dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {E V W : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [PolynormableSpace ℂ V] [FirstCountableTopology V] [T2Space V] [CompleteSpace V]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [PolynormableSpace ℂ W] [FirstCountableTopology W] [T2Space W] [CompleteSpace W]
  {ρ : A.G → E →L[ℂ] E} {M : Induction.Model U.G U.G V W 1 ρ}
  {K : Picture M U.native.K} {ds : Measure u.frame.native.W.small} [ds.IsHaarMeasure]
  {θ : u.frame.native.W.small → ℂ}
  {I J₀ I₀ X₀ Y₀ T : Type}
  [TopologicalSpace X₀] [CompactSpace X₀] [TopologicalSpace Y₀] [T2Space Y₀]
  [NormedAddCommGroup T] [NormedSpace ℝ T] {r₀ : J₀ → T → U.G}
  {V₀ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
  {pr : U.G → Y₀} {C : Bundle pr I V₀}
  {F₀ : Type} [AddCommGroup F₀] [Module ℂ F₀] [UniformSpace F₀] [IsUniformAddGroup F₀]
  [ContinuousSMul ℂ F₀] [CompleteSpace F₀] [FirstCountableTopology F₀]

omit [IsUniformAddGroup E] [T2Space E] [PolynormableSpace ℂ V]
  [FirstCountableTopology V] [T2Space V] [CompleteSpace V]
  [PolynormableSpace ℂ W] [FirstCountableTopology W] [T2Space W] [CompleteSpace W]
  [T2Space Y₀] in
theorem Profile.SmoothSection.lift (h : Profile.SmoothSection M)
    (cosets : Cosets C u.frame.native.W.small.subtype θ)
    (charts : SmoothCharts C (NativeCoordinates.action u.second.e) r₀)
    (w : W) (i) (l : E →L[ℂ] ℂ) :
    ContDiff ℝ ∞ (fun x ↦ l (M.fib.ev (C.lift i x) w)) := by
  let p := u.frame.native
  have a := p.splitCoordinates
  have hj := a.middle p.space p.form
  obtain ⟨z,hz,⟨hc⟩⟩ := p.forms.target_chart p.space hj p.form p.diagonal a.image
    u.C₃.cont F.cont (u.C₂.finite (F.phase k).target)
  obtain ⟨q,hq,b,rfl⟩ := Profile.in_polar l
  exact (h w q hq).matrix b hz hc u.C₂.cont (cosets.lift i) (charts.lift i).fst

end Directional

end BMSZ.Theory.GoodIntegral
