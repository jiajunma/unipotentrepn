import CombUnipotent.Theory.GoodIntegralSourceWeight

/-! # Smooth compact families after subgroup averaging -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing Analysis.OpenCell.Kernel
open MeasureTheory Filter Topology
open scoped Classical ContDiff

namespace Directional

variable {H S I Y₀ V : Type} [Group H] [TopologicalSpace H] [Group S]
  [TopologicalSpace Y₀] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {pr : H → Y₀} {η : S →* H} {θ : S → ℂ} {P : Bundle pr I V}

variable {D F L T J : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [AddCommGroup L] [Module ℂ L] [UniformSpace L] [IsUniformAddGroup L]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  {B : H →* (D →L[ℝ] D)} [MeasurableSpace S] {ds : Measure S}
  {q : J → T → H} {v : F → H → ℂ}

variable {G E W : Type} [Group G]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Induction.Model H H F W χ ρ}
open BoundedContinuousFunction
variable [IsTopologicalGroup H] [TopologicalSpace S] [SecondCountableTopology S]
  [OpensMeasurableSpace S] [MeasurableMul S] [FiniteDimensional ℝ D]
  [ds.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts ds] [SFinite ds]

theorem inverse_word {X K : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace K] {u : X → K → H}
    (hu : Schwartz.Word u) : Schwartz.Word (fun x k ↦ (u x k)⁻¹) := by
  induction hu with
  | compact _ ha => exact .compact _ ha.inv
  | line _ hd a => exact .line _ hd.inverse a
  | mul _ _ i j =>
    simp only [mul_inv_rev]
    exact .mul j i

/-- Smoothness with compact parameters in the uniform norm. -/
def WordSmooth (f : H → ℂ) : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (K : Type) [TopologicalSpace K] [CompactSpace K]
    (u : X → K → H), Schwartz.Word u → ∃ v : X → C(K,ℂ),
      ContDiff ℝ ∞ v ∧ ∀ x k, v x k = f (u x k)

omit [IsUniformAddGroup L] [IsUniformAddGroup F] in
theorem scalar_smooth (Z : Source L B η ds θ q v)
    (h : Schwartz.Full (size B) Z.sample)
    (hp : IsProperMap (graph B)) (he : IsProperMap η)
    (hθ : Polynomial B η θ) (hc : Continuous θ) (f : F) : WordSmooth (v f) := by
  obtain ⟨b,rfl⟩ := Z.onto f
  obtain ⟨n,hn⟩ := weighted_character (ds := ds) hp he hθ hc
  intro X _ _ _ K _ _ u hu
  obtain ⟨A,hA⟩ := compact_average (K := K) he.continuous hn
  obtain ⟨S,hS,hv⟩ := h.rapid b X K _ (inverse_word hu) n
  refine ⟨fun x ↦ A (S x),(A.restrictScalars ℝ).contDiff.comp hS,fun x k ↦ ?_⟩
  rw [hA,Z.formula]
  apply integral_congr_ae
  exact Eventually.of_forall fun s ↦ by
    simp only [hv]
    rw [← mul_assoc,div_mul_cancel₀]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (size_pos _ _).ne')

theorem Localizes.smooth (hl : Localizes M) (h : ∀ f, WordSmooth (M.value f))
    (w : W) (l : E →L[ℂ] ℂ) : WordSmooth (fun y ↦ l (M.fib.ev y w)) := by
  intro X _ _ _ K _ _ u hu
  have := FiniteDimensional.proper ℝ X
  have reps (x : X) : ∃ v : X → C(K,ℂ), ContDiff ℝ ∞ v ∧
      ∀ y ∈ Metric.closedBall x 1, ∀ k, v y k = l (M.fib.ev (u y k) w) := by
    let C := Metric.closedBall x 1 ×ˢ (Set.univ : Set K)
    have hc : IsCompact C := (isCompact_closedBall _ _).prod isCompact_univ
    obtain ⟨f,hf⟩ := hl w l _ (hc.image hu.continuous)
    obtain ⟨v,hv,he⟩ := h f X K u hu
    exact ⟨v,hv,fun y hy k ↦ (he y k).trans (hf _ ⟨(y,k),⟨hy,Set.mem_univ _⟩,rfl⟩)⟩
  choose v hv he using reps
  have hz (x : X) := he x x (Metric.mem_closedBall_self zero_le_one)
  refine ⟨fun x ↦ v x x,contDiff_iff_contDiffAt.mpr fun x ↦ ?_,hz⟩
  apply (hv x).contDiffAt.congr_of_eventuallyEq
  filter_upwards [Metric.closedBall_mem_nhds x zero_lt_one] with y hy
  exact ContinuousMap.ext fun k ↦ (hz y k).trans (he x y hy k).symm

end Directional

end BMSZ.Theory.GoodIntegral
