import CombUnipotent.Theory.WavefrontVectorSaturated

/-! # The actual quotient on the smaller group is a full vector section model -/

noncomputable section

namespace BMSZ.Theory.WavefrontRow
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.QuotientDual Analysis.OpenCell.Kernel
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}

variable {E V W : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E] [T2Space E]
  [PolynormableSpace ℂ V] [FirstCountableTopology V] [CompleteSpace V] [T2Space V]
  [PolynormableSpace ℂ W] [FirstCountableTopology W] [CompleteSpace W] [T2Space W]
  {ρ : A.G →* (E →L[ℂ] E)} {M : Induction.Model U.G U.G V W 1 ρ}
  {K : Picture M U.native.K} (u : F.Coordinates k) {ds : Measure u.frame.native.W.small}
  [ds.IsHaarMeasure] {ψ : u.frame.native.large →* ℂ}
  {I J₀ I₀ X₀ Y₀ T : Type}
  [TopologicalSpace X₀] [CompactSpace X₀] [TopologicalSpace Y₀] [T2Space Y₀]
  [NormedAddCommGroup T] [NormedSpace ℝ T] {r₀ : J₀ → T → U.G}
  {V₀ Z₁ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
  [FiniteDimensional ℝ V₀] [MeasurableSpace V₀] [BorelSpace V₀]
  {pr : U.G → Y₀} {C : Bundle pr I V₀}
  {F₀ : Type} [AddCommGroup F₀] [Module ℂ F₀] [UniformSpace F₀] [IsUniformAddGroup F₀]
  [ContinuousSMul ℂ F₀] [CompleteSpace F₀] [FirstCountableTopology F₀]

set_option maxHeartbeats 1650000 in
theorem vector_native (L : TargetSections K u.frame.native.Y ds (smallCharacter u ψ)
      r₀ C F₀ I₀ X₀ Z₁) (hpr : Continuous pr) {d : ℝ}
    (hc : Diagonal.Forms.Controlled u.frame.native.Y (smallCharacter u ψ) 1 ρ d)
    (hρ : ∀ x, Continuous fun g ↦ ρ g x) (hσ : WeakOn M.L {g | Direction g}) :
    Nonempty (VectorSection u ψ ρ (Sections.induced U M.δ M.target)) := by
  have hd := Chart.elementary u L hpr hc hρ hσ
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
  have hw : Regular U.native.K.subtype {d | Direction d} M.target :=
    (Chart.regular u hσ).quotient hs.open_surjective.2 e.equivariant
  exact vector_of_saturated u e hs L.left L.right L.cosets.lift L.charts.lift hw
    (Chart.induced u L hpr hc hd hσ)

end BMSZ.Theory.WavefrontRow
