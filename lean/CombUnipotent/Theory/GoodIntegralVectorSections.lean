import CombUnipotent.Theory.GoodIntegralVectorSource
import CombUnipotent.Theory.GoodIntegralSmallSections

/-! # The two complete small-side section models from the same local geometry -/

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

open Analysis.OpenCell.Induction.Packing Analysis.OpenCell.Kernel
open Analysis.OpenCell Analysis.Positive

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
  rowUniform conjugateUniform rowGroup

variable {A : Stage} {UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {i : Cases s xs} (Z : Weak.Diagrams A.toClassicalGroup UG RG s xs q i)
  {X : Smooth A}

attribute [local instance] conjugateGroup

namespace VectorGraph

def conjugate (X : Smooth A) : A.G →* (Bar X.E →L[ℂ] Bar X.E) where
  toFun := Bar.action X
  map_one' := ContinuousLinearMap.ext fun x ↦ by
    change X.π 1 (Bar.ofBar x) = Bar.ofBar x
    rw [map_one]
    rfl
  map_mul' g h := ContinuousLinearMap.ext fun x ↦ by
    change X.π (g*h) (Bar.ofBar x) = X.π g (X.π h (Bar.ofBar x))
    rw [map_mul]
    rfl

end VectorGraph

open VectorGraph
attribute [local instance] VectorGraph.uniform VectorGraph.convex

set_option maxHeartbeats 2300000 in
theorem small_sections (X : Smooth A)
    (hX : @CompleteSpace X.E (IsTopologicalAddGroup.rightUniformSpace _))
    {k : Cases s xs} {u : Z.family.Coordinates k}
    {ψ : u.frame.native.large →* ℂ} (hψ : u.frame.native.Natural ψ)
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
    ∃ Y, SmallSections Z X u ψ Y := by
  have : CompleteSpace X.E := hX
  have : CompleteSpace (Bar X.E) := hX
  have := FiniteDimensional.completeSpace ℝ (Schwartz.Tangent u)
  let : SecondCountableTopology u.frame.native.W.small :=
    inferInstanceAs (SecondCountableTopology (u.frame.native.W.small : Set UG.G))
  let ds : Measure u.frame.native.W.small := Measure.haar
  obtain ⟨L⟩ := Schwartz.small_space u
  obtain ⟨B⟩ := exhaustion (H := UG.G)
  obtain ⟨D,hd⟩ := CompactJet.finite_frame u.C₂.cont hv hc
  obtain ⟨ht,ht'⟩ := scalar_bounds u hψ
  let J := VectorGraph.Index D X.E × VectorGraph.Index D (Bar X.E)
  have hl : Function.Surjective (Prod.fst : J → _) :=
    fun i ↦ ⟨(i,zeroIndex D (Bar X.E)),rfl⟩
  have hr : Function.Surjective (Prod.snd : J → _) :=
    fun i ↦ ⟨(zeroIndex D X.E,i),rfl⟩
  obtain ⟨F,M,K,R,hσ⟩ := sections (ds := ds) u hv hc hd hpr Q T L ht
    (preserved u ψ) X.π B hl
  obtain ⟨F',N,K',R',hπ⟩ := sections (ds := ds) u hv hc hd hpr Q' T' L ht'
    (preserved_dual u ψ) (conjugate X) B hr
  have : FirstCountableTopology (graph X.E D u.frame.native.W.small
      (targetScalar (ψ.comp (smallLift u.frame.native.diagonal)))) := countable hd.1
  have : FirstCountableTopology (graph (Bar X.E) D u.frame.native.W.small
      (targetScalar (fun x ↦ ((ψ.comp (smallLift u.frame.native.diagonal)) x)⁻¹))) :=
    countable hd.1
  have : CompleteSpace (graph X.E D u.frame.native.W.small
      (targetScalar (ψ.comp (smallLift u.frame.native.diagonal)))) := complete hd.2.1
  have : CompleteSpace (graph (Bar X.E) D u.frame.native.W.small
      (targetScalar (fun x ↦ ((ψ.comp (smallLift u.frame.native.diagonal)) x)⁻¹))) :=
    complete hd.2.1
  have hs : Schwartz.Full (size (NativeCoordinates.action u.second.e)) R.source.sample := by
    rw [hσ]
    exact L.full
  have hs' : Schwartz.Full (size (NativeCoordinates.action u.second.e)) R'.source.sample := by
    rw [hπ]
    exact L.full
  exact ⟨_,.charts (R.compact ht hs) (R'.compact ht' hs') hpr hs hs'⟩

end Directional

end BMSZ.Theory.GoodIntegral
