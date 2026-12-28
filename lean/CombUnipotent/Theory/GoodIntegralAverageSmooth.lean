import CombUnipotent.Theory.GoodIntegralAverageQuotient

/-! # Smooth scalar sections and compact local surjectivity of the quotient -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Filter Topology Metric BoundedContinuousFunction
open scoped Classical ContDiff

namespace Directional.Schwartz

variable {X P G V A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace P] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {B : G →* A} {u : V → G} {w a : X → P → G}
open MeasureTheory
variable {J T L D F S : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T] {q : J → T → G}
  [AddCommGroup L] [Module ℂ L] [UniformSpace L]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F]
  [Group S] [MeasurableSpace S] {ds : Measure S} {θ : S → ℂ}
  {M : G →* (D →L[ℝ] D)} {η : S →* G} {v : F → G → ℂ} {e : G → L →L[ℂ] ℂ}
  [TopologicalSpace S] [OpensMeasurableSpace S] [MeasurableMul S]
  [FiniteDimensional ℝ D] [ds.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts ds]
  [SFinite ds] [IsUniformAddGroup L] [FirstCountableTopology L] [CompleteSpace L]
  (h : Full (size M) e) (hp : IsProperMap (graph M)) (he : IsProperMap η)
  (ht : Polynomial M η θ) (htc : Continuous θ)

namespace ScalarImage

variable (I : ScalarImage M η ds θ q e)

omit [TopologicalSpace S] [OpensMeasurableSpace S] [MeasurableMul S]
  [FiniteDimensional ℝ D] [ds.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts ds]
  [SFinite ds] in
theorem derivative (h : Full (size M) e) : InfinitesimalAction I.action := by
  apply averaged I.source I.action (fun g y f ↦ I.right g f y)
  rw [I.sample]
  exact h.translations

include h hp he ht htc in
omit [IsUniformAddGroup L] [FirstCountableTopology L] [CompleteSpace L] in
theorem smooth [SecondCountableTopology S] (f : I.F) :
    WordSmooth (I.value f) :=
  scalar_smooth I.source (I.sample.symm ▸ h) hp he ht htc f

end ScalarImage

variable {I Y₀ V₀ : Type} [TopologicalSpace Y₀] [NormedAddCommGroup V₀]
  [InnerProductSpace ℝ V₀] {pr : G → Y₀} {P : Kernel.Bundle pr I V₀}

omit [TopologicalSpace S] [OpensMeasurableSpace S] [FiniteDimensional ℝ D]
  [IsFiniteMeasureOnCompacts ds] [SFinite ds] [IsUniformAddGroup L]
  [FirstCountableTopology L] [CompleteSpace L] [IsTopologicalGroup G] in
theorem ScalarImage.transition (J : ScalarImage M η ds θ q e)
    (Q : Cosets P η θ) (f : J.F) {x y : G} (hxy : pr x = pr y) :
    J.value f x = P.C x y * J.value f y := by
  obtain ⟨s,rfl⟩ := (Q.quotient x y).mp hxy
  have hn := Q.normalized s⁻¹ y
  have hv := averaged_character J.source Q s⁻¹ f y
  rw [inv_inv] at hn hv
  rw [← hv,← mul_assoc,mul_comm _ (θ s⁻¹),hn,one_mul]

omit [CompleteSpace A] in
theorem matrix_values {a : G → ℂ} (h : WordSmooth a)
    (hu : Extension.Product {d | Direction d} u)
    (c : Extension.MatrixFrame B u) (hc : Continuous B)
    (hm : ContDiff ℝ ∞ (B ∘ u)) [FiniteDimensional ℝ V]
    {x : X → G} (hx : Continuous x) (hd : ContDiff ℝ ∞ (B ∘ x)) :
    ContDiff ℝ ∞ (a ∘ x) := by
  obtain ⟨z,_,hz,he⟩ := c.retract hc hu.continuous hu.zero hm
  apply Extension.ordinary_in_matrix hz he _ hx hd
  intro g
  obtain ⟨v,hv,ha⟩ := h V Unit _
    ((Word.compact (fun _ ↦ g) continuous_const).mul (Profile.compact_word hu))
  have hs := ((ContinuousMap.evalCLM ℂ ()).restrictScalars ℝ).contDiff.comp hv
  have e : ⇑((ContinuousMap.evalCLM ℂ ()).restrictScalars ℝ) ∘ v =
      fun t ↦ a (g*u t) := funext fun t ↦ ha t ()
  rwa [e] at hs

end Directional.Schwartz

end BMSZ.Theory.GoodIntegral
