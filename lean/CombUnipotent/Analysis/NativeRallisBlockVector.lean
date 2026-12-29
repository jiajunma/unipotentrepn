import CombUnipotent.Analysis.NativeRallisBlockVectorLocal
import CombUnipotent.Analysis.NativeRallisBlockPreserved

/-! # The full vector-valued induced model on the given blocks -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace Directional.OnBlocks

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.BlockRow Diagonal.Forms
open Analysis.RootDensity

attribute [local instance] ClassicalGroup.dk_compact

variable {A U R : ClassicalGroup} {s : Kind}
  {F : BlockRow A U R s}
  (u : F.Coordinates)

open Analysis.OpenCell.Kernel Analysis.Positive
open scoped InnerProductSpace ContDiff
attribute [local instance] dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv BlockPlane.locally_small BlockPlane.locally_large

namespace VectorSections
open Directional.VectorGraph

attribute [local instance] VectorGraph.uniform

variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E]
  {D : Set (ℝ → U.G)} {v : TargetSchwartz.Tangent u → U.G}
  (hv : Extension.Product {d | Direction d} v)
  (c : Extension.MatrixFrame (NativeCoordinates.action u.second.e) v)
  (hd : CompactJet.Detects D)
  {ds : Measure u.frame.native.W.small} [ds.IsHaarMeasure]
  {θ : u.frame.native.W.small → ℂ}
  {I Y₀ : Type} [TopologicalSpace Y₀] [T2Space Y₀]
  {V₀ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
  [FiniteDimensional ℝ V₀] {pr : U.G → Y₀} {C : Bundle pr I V₀}
  (hpr : Continuous pr) (Q : Cosets C u.frame.native.W.small.subtype θ)
  (T : SmoothCharts C (NativeCoordinates.action u.second.e) (fun y t ↦ y * v t))
  (L : Schwartz.Space (size (NativeCoordinates.action u.second.e)))

omit [ds.IsHaarMeasure] in
theorem source (J : Schwartz.ScalarImage (NativeCoordinates.action u.second.e)
    u.frame.native.W.small.subtype ds θ (fun y t ↦ y * v t) L.e)
    {w : J.F → U.G → ℂ} (hj : w = J.value) :
    ∃ Z : Packing.Source L.L (NativeCoordinates.action u.second.e) u.frame.native.W.small.subtype
      ds θ (fun y t ↦ y * v t) w, Z.sample = L.e := by
  subst w
  exact ⟨J.source,J.sample⟩

variable [CompleteSpace E] [FirstCountableTopology E]

include hv c hd hpr Q T in
set_option maxHeartbeats 950000 in
theorem sections (ht : ScalarBound u θ)
    (hp : Preserves u.frame.embedding u.frame.native.W.small θ)
    (ρ : A.G →* (E →L[ℂ] E)) (B : Exhaustion U.G) {J₀ : Type} {p : J₀ → Index D E}
    (hj : Function.Surjective p) :
    ∃ (J : Schwartz.ScalarImage (NativeCoordinates.action u.second.e)
        u.frame.native.W.small.subtype ds θ (fun y t ↦ y * v t) L.e)
      (M : Induction.Model U.G U.G J.F (graph E D u.frame.native.W.small θ) 1 ρ)
      (K : Picture M U.native.K)
      (Z : SourceSections u K ds θ (fun y t ↦ y * v t) C L.L J₀ B.X), Z.source.sample = L.e := by
  let : SecondCountableTopology u.frame.native.W.small :=
    inferInstanceAs (SecondCountableTopology (u.frame.native.W.small : Set U.G))
  have he : IsProperMap u.frame.native.W.small.subtype :=
    u.frame.native.closed.isProperMap_subtypeVal
  have := FiniteDimensional.completeSpace ℝ (TargetSchwartz.Tangent u)
  obtain ⟨J⟩ := L.full.image (ds := ds) (model_proper u) he ht.2 ht.1 hv c u.C₂.cont
    (Schwartz.covers_translates v)
  obtain ⟨M,K,hm,ev,ha,hb,hk⟩ := model hv c u.C₂.cont hd u.frame.native.par ρ J.value
    continuous_subtypeVal hp (scalar_values u Q L J ht) J.action J.right
  obtain ⟨Z,hz⟩ := source u L J hm
  exact ⟨J,M,K,{
    source := Z
    cosets := Q
    charts := T
    left := ha
    right := hb
    base := hk
    localizes := localizes u hv c hd hpr Q T L J M ev hm
    probes := fun j ↦ probes M ev hd.2.1 B (p j)
    topology := VectorGraph.reindex (probe_topology M ev hd.2.1 B) hj
  },hz⟩

end VectorSections
end Directional.OnBlocks

end BMSZ.Theory.GoodIntegral
