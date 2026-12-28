import CombUnipotent.Theory.GoodIntegralAverageSmooth

/-! # The quotient realizes exactly the local smooth bundle sections -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Filter Topology Metric BoundedContinuousFunction
open scoped Classical ContDiff

namespace Directional.Schwartz

variable {X P G V A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace P] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {B : G →* A} {u : V → G} {w a : X → P → G}
open MeasureTheory
variable {J T L D F S : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T] {q : J → T → G}
  [AddCommGroup L] [Module ℂ L] [UniformSpace L]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F]
  [Group S] [MeasurableSpace S] {ds : Measure S} {θ : S → ℂ}
  {M : G →* (D →L[ℝ] D)} {η : S →* G} {v : F → G → ℂ} {e : G → L →L[ℂ] ℂ}
  [TopologicalSpace S] [OpensMeasurableSpace S] [MeasurableMul S]
  [FiniteDimensional ℝ D] [ds.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts ds]
  [SFinite ds] [IsUniformAddGroup L] [FirstCountableTopology L] [CompleteSpace L]
  (h : Full (size M) e) (hp : IsProperMap (graph M)) (he : IsProperMap η)
  (ht : Polynomial M η θ) (htc : Continuous θ)
  [SecondCountableTopology S]
  {I Y₀ V₀ : Type} [TopologicalSpace Y₀] [NormedAddCommGroup V₀]
  [InnerProductSpace ℝ V₀] {pr : G → Y₀} {P : Kernel.Bundle pr I V₀}
  (J' : ScalarImage M η ds θ q e)
  (Q : Cosets P η θ) (C : SmoothCharts P M q)

include h hp he ht htc Q C in
omit [IsUniformAddGroup L] [CompleteSpace L] [FirstCountableTopology L] in
theorem ScalarImage.section (hu : Extension.Product {d | Direction d} u)
    (c : Extension.MatrixFrame M u) (hc : Continuous M) (f : J'.F) :
    P.Smooth (J'.value f) := by
  have := FiniteDimensional.completeSpace ℝ V
  have := FiniteDimensional.completeSpace ℝ D
  exact ⟨fun x y hxy ↦ J'.transition Q f hxy,fun i ↦
    matrix_values (J'.smooth h hp he ht htc f) hu c hc (word_regular hc hu)
      (Q.lift i) (C.lift i).fst⟩

include hp he Q C in
omit [SFinite ds] [SecondCountableTopology S] [IsUniformAddGroup L]
  [CompleteSpace L] [FirstCountableTopology L] in
theorem ScalarImage.local_values [IsTopologicalGroup S] [ds.IsOpenPosMeasure]
    [T2Space G] [T2Space Y₀] [FiniteDimensional ℝ V₀]
    (hpr : Continuous pr) {f : G → ℂ} (hf : P.Smooth f) {K : Set G} (hk : IsCompact K) :
    ∃ x : J'.F, ∀ y ∈ K, J'.value x y = f y := by
  let ev (y : G) := (ContinuousLinearMap.proj y).comp J'.value
  have hv : ∀ y a, ev y a = J'.value a y := fun _ _ ↦ rfl
  have ha := (J'.source.compactImage hv).contains Q C hp he
  obtain ⟨x,hx⟩ := contains_local ha hf (hk.image hpr)
  exact ⟨x,fun y hy ↦ hx y (Set.mem_image_of_mem pr hy)⟩

include h hp he ht htc Q C in
omit [IsUniformAddGroup L] [CompleteSpace L] [FirstCountableTopology L] in
theorem ScalarImage.bundle [IsTopologicalGroup S] [ds.IsOpenPosMeasure]
    [T2Space G] [T2Space Y₀] [FiniteDimensional ℝ V₀]
    (hpr : Continuous pr) (hu : Extension.Product {d | Direction d} u)
    (c : Extension.MatrixFrame M u) (hc : Continuous M) (f : G → ℂ) :
    P.Smooth f ↔ ∀ K : Set G, IsCompact K → ∃ x : J'.F, ∀ y ∈ K, J'.value x y = f y := by
  constructor
  · exact fun hf _ hk ↦ J'.local_values hp he Q C hpr hf hk
  intro hK
  refine ⟨fun x y hxy ↦ ?_,fun i ↦ ?_⟩
  · obtain ⟨v,hv⟩ := hK {x,y} ((Set.finite_singleton _).insert _).isCompact
    rw [← hv x (by simp),← hv y (by simp)]
    exact J'.transition Q v hxy
  · have := FiniteDimensional.proper ℝ V₀
    apply contDiff_iff_contDiffAt.mpr
    intro x
    obtain ⟨v,hv⟩ := hK _ ((isCompact_closedBall x 1).image (Q.lift i))
    apply ((J'.section h hp he ht htc Q C hu c hc v).2 i).contDiffAt.congr_of_eventuallyEq
    filter_upwards [closedBall_mem_nhds x zero_lt_one] with y hy
    exact (hv _ (Set.mem_image_of_mem _ hy)).symm

end Directional.Schwartz

end BMSZ.Theory.GoodIntegral
