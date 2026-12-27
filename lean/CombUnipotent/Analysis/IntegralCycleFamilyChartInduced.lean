import CombUnipotent.Analysis.IntegralCycleFamilyChartControlled

/-! # Automatic strong continuity of the induced representation -/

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
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E] [T2Space E]
  [PolynormableSpace ℂ V] [FirstCountableTopology V] [CompleteSpace V] [T2Space V]
  [PolynormableSpace ℂ W] [FirstCountableTopology W] [CompleteSpace W] [T2Space W]
  {ρ : A.G →* (E →L[ℂ] E)} {M : Induction.Model U.G U.G V W 1 ρ}
  {K : Picture M U.native.K} (u : F.Coordinates k) {ds : Measure u.frame.native.W.small}
  [ds.IsHaarMeasure] {θ : u.frame.native.W.small → ℂ}
  {I J₀ I₀ X₀ Y₀ T : Type}
  [TopologicalSpace X₀] [CompactSpace X₀] [TopologicalSpace Y₀] [T2Space Y₀]
  [NormedAddCommGroup T] [NormedSpace ℝ T] {r₀ : J₀ → T → U.G}
  {V₀ Z₁ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
  [FiniteDimensional ℝ V₀] [MeasurableSpace V₀] [BorelSpace V₀]
  {pr : U.G → Y₀} {C : Bundle pr I V₀}
  {F₀ : Type} [AddCommGroup F₀] [Module ℂ F₀] [UniformSpace F₀] [IsUniformAddGroup F₀]
  [ContinuousSMul ℂ F₀] [CompleteSpace F₀] [FirstCountableTopology F₀]

set_option maxHeartbeats 1500000 in
/-- The extension map onto the fixed sections transports the strong
continuity of the scalar action. No prior bound on the induced cycle
or irreducibility of the sections enters here. -/
theorem induced (L : TargetSections K u.frame.native.Y ds θ r₀ C F₀ I₀ X₀ Z₁)
    (hpr : Continuous pr) {d : ℝ} (hc : Diagonal.Forms.Controlled u.frame.native.Y θ 1 (⇑ρ) d)
    (hd : ∀ w, Continuous fun g ↦ M.δ g w)
    (hσ : WeakOn M.L {g | Direction g}) (y : fixed M.δ) :
    Continuous fun b ↦ M.target b y := by
  let p := u.frame.native
  let : SecondCountableTopology p.W.small :=
    inferInstanceAs (SecondCountableTopology (p.W.small : Set U.G))
  have a := p.splitCoordinates
  have hj := a.middle p.space p.form
  have hY := a.stabilizers p.hflag
  obtain ⟨ha,hb,_⟩ := a.continuous p.space hj p.diagonal p.form hY
  obtain ⟨hA,hB⟩ := p.forms.heights p.space hj p.form p.diagonal a.image hY
    u.C₃.cont ha F.cont continuous_subtypeVal (u.C₂.finite (F.phase k).target).isCompact
  obtain ⟨e,hs,_⟩ := (L.matrix hc).produce (μ := A.dg) hA hB continuous_subtypeVal
    p.small_ker hb continuous_subtypeVal hpr (fun g ↦ by simp) hd
  obtain ⟨z,rfl⟩ := hs.open_surjective.2 y
  simp only [← e.equivariant]
  exact e.map.continuous.comp (right_continuous (S := ⇑M.L) (target u hσ) z)

end Chart

end Family
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
