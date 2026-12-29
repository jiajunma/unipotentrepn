import CombUnipotent.Analysis.NativeRallisExponent

/-!
# Construction of the vector section spaces on the common parabolic

Take a product of the two probe index sets. Both projections are onto,
so the scalarized topology on either vector space remains unchanged.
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
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]

open VectorGraph
attribute [local instance] VectorGraph.uniform VectorGraph.convex

variable (π : AG.G →* (E →L[ℂ] E)) (σ : AG.G →* (H →L[ℂ] H))
    {u : Z.Coordinates k} {ψ : u.frame.native.large →* ℂ}

set_option maxHeartbeats 2300000 in
theorem target_charts_for {ν : ℝ} (hψ : SiegelCharacter u ψ ν)
    {v : Schwartz.Tangent u → UG.G} (hv : Extension.Product {d | Direction d} v)
    (hc : Extension.MatrixFrame (NativeCoordinates.action u.second.e) v)
    {I Y₀ V₀ : Type} [TopologicalSpace Y₀] [T2Space Y₀]
    [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    [MeasurableSpace V₀] [BorelSpace V₀] {pr : UG.G → Y₀} {C C' : Bundle pr I V₀}
    (hpr : Continuous pr)
    (Q : Cosets C u.frame.native.W.small.subtype
      (targetScalar (ψ.comp (smallLift u.frame.native.diagonal))))
    (Q' : Cosets C' u.frame.native.W.small.subtype
      (targetScalar (fun x ↦ ((ψ.comp (smallLift u.frame.native.diagonal)) x)⁻¹)))
    (T : SmoothCharts C (NativeCoordinates.action u.second.e) (fun y t ↦ y * v t))
    (T' : SmoothCharts C' (NativeCoordinates.action u.second.e) (fun y t ↦ y * v t)) :
    ∃ Y, InducedCharts π σ u ψ Y := by
  have := FiniteDimensional.completeSpace ℝ (Schwartz.Tangent u)
  let : SecondCountableTopology u.frame.native.W.small :=
    inferInstanceAs (SecondCountableTopology (u.frame.native.W.small : Set UG.G))
  let ds : Measure u.frame.native.W.small := Measure.haar
  obtain ⟨L⟩ := Schwartz.small_space u
  obtain ⟨B⟩ := exhaustion (H := UG.G)
  obtain ⟨D,hd⟩ := CompactJet.finite_frame u.C₂.cont hv hc
  obtain ⟨ht,ht'⟩ := hψ.bounds
  let J := VectorGraph.Index D E × VectorGraph.Index D H
  have hl : Function.Surjective (Prod.fst : J → _) :=
    fun i ↦ ⟨(i,zeroIndex D H),rfl⟩
  have hr : Function.Surjective (Prod.snd : J → _) :=
    fun i ↦ ⟨(zeroIndex D E,i),rfl⟩
  obtain ⟨F,M,K,R,hσ⟩ := sections (ds := ds) u hv hc hd hpr Q T L ht
    (preserved u ψ) π B hl
  obtain ⟨F',N,K',R',hπ⟩ := sections (ds := ds) u hv hc hd hpr Q' T' L ht'
    (preserved_dual u ψ) σ B hr
  have : FirstCountableTopology (graph E D u.frame.native.W.small
      (targetScalar (ψ.comp (smallLift u.frame.native.diagonal)))) := countable hd.1
  have : FirstCountableTopology (graph H D u.frame.native.W.small
      (targetScalar (fun x ↦ ((ψ.comp (smallLift u.frame.native.diagonal)) x)⁻¹))) :=
    countable hd.1
  have : CompleteSpace (graph E D u.frame.native.W.small
      (targetScalar (ψ.comp (smallLift u.frame.native.diagonal)))) := complete hd.2.1
  have : CompleteSpace (graph H D u.frame.native.W.small
      (targetScalar (fun x ↦ ((ψ.comp (smallLift u.frame.native.diagonal)) x)⁻¹))) :=
    complete hd.2.1
  have hs : Schwartz.Full (size (NativeCoordinates.action u.second.e)) R.source.sample := by
    rw [hσ]
    exact L.full
  have hs' : Schwartz.Full (size (NativeCoordinates.action u.second.e)) R'.source.sample := by
    rw [hπ]
    exact L.full
  exact ⟨_,.charts (R.compact ht hs) (R'.compact ht' hs') hpr hs hs'⟩

set_option maxHeartbeats 1600000 in
theorem target_exists_for {ν : ℝ} (hψ : SiegelCharacter u ψ ν) :
    ∃ Y, InducedCharts π σ u ψ Y := by
  obtain ⟨v,hv,⟨hc⟩⟩ := Schwartz.small_chart u
  obtain ⟨h₁,h₂⟩ := hψ.bounds
  have := Slice.hausdorff u
  obtain ⟨d,C,C',Q,Q',D,D'⟩ := Slice.bundles u hv
    (ψ.comp (smallLift u.frame.native.diagonal)) h₁.1 h₂.1
  exact target_charts_for π σ hψ hv hc (Slice.continuous_base u) Q Q' D D'

theorem target_charts (hψ : u.frame.native.Natural ψ)
    {v : Schwartz.Tangent u → UG.G} (hv : Extension.Product {d | Direction d} v)
    (hc : Extension.MatrixFrame (NativeCoordinates.action u.second.e) v)
    {I Y₀ V₀ : Type} [TopologicalSpace Y₀] [T2Space Y₀]
    [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    [MeasurableSpace V₀] [BorelSpace V₀] {pr : UG.G → Y₀} {C C' : Bundle pr I V₀}
    (hpr : Continuous pr)
    (Q : Cosets C u.frame.native.W.small.subtype
      (targetScalar (ψ.comp (smallLift u.frame.native.diagonal))))
    (Q' : Cosets C' u.frame.native.W.small.subtype
      (targetScalar (fun x ↦ ((ψ.comp (smallLift u.frame.native.diagonal)) x)⁻¹)))
    (T : SmoothCharts C (NativeCoordinates.action u.second.e) (fun y t ↦ y * v t))
    (T' : SmoothCharts C' (NativeCoordinates.action u.second.e) (fun y t ↦ y * v t)) :
    ∃ Y, InducedCharts π σ u ψ Y :=
  target_charts_for π σ (.of_natural hψ) hv hc hpr Q Q' T T'

theorem target_exists (hψ : u.frame.native.Natural ψ) :
    ∃ Y, InducedCharts π σ u ψ Y :=
  target_exists_for π σ (.of_natural hψ)

end BMSZ.Theory.GoodIntegral.Directional
