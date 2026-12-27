import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzProper

/-! # Rapid estimates on the intermediate induced model -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel MeasureTheory Filter Topology Metric
open scoped Classical

open Packing
variable {G H E F W : Type*} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Model H H F W χ ρ}

variable {U D : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {S : Type*} [Group S] {A : G → U →L[ℝ] U} {B : H →* (D →L[ℝ] D)}
  {ι : G →* H} {η : S →* H} {I X : Type*} [TopologicalSpace X] [CompactSpace X]
  {Z : Type} [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace S]
  [IsTopologicalGroup S] [MeasurableSpace S] [OpensMeasurableSpace S] [MeasurableMul S]
  [FiniteDimensional ℝ D] {ds : Measure S} [ds.IsMulLeftInvariant]
  [IsFiniteMeasureOnCompacts ds] [SFinite ds] {θ : S → ℂ}

omit [TopologicalSpace H] [IsTopologicalGroup H] in
theorem MatrixTest.test_le (J : MatrixTest M X Z) (w : W) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x, J.p (M.fib.ev (J.base x) (J.R w)) ≤ a) : J.test w ≤ a := by
  have hb : BddAbove (Set.range fun x ↦ J.p.comp
      ((M.fib.ev (J.base x)).comp J.R).toLinearMap) := by
    rw [Seminorm.bddAbove_range_iff]
    intro v
    exact (isCompact_range (J.hp.comp (J.ev (J.R v)))).bddAbove
  rw [MatrixTest.test,Seminorm.iSup_apply hb]
  exact Real.iSup_le h ha

variable [MeasurableSpace G] [TopologicalSpace G] [MeasurableMul G] [OpensMeasurableSpace G]
  {μ : Measure G} [μ.IsMulLeftInvariant] [SFinite μ] [IsFiniteMeasureOnCompacts μ]
  [IsTopologicalAddGroup E] [CompleteSpace F] [FirstCountableTopology F] [PolynormableSpace ℂ F]

theorem rapid_of_induced
    (P : Blocks A B ι η) (hp : IsProperMap (graph B)) (he : IsProperMap η)
    (hθ : Polynomial B η θ) (hc : Continuous θ)
    (hF : Induced M B η ds θ) (ha : ∀ g y, M.a g y = ι g⁻¹ * y)
    (ev : H → F →L[ℂ] ℂ) (hv : ∀ y f, ev y f = M.value f y)
    (J : I → MatrixTest M X Z) (hy : ∀ i, Continuous (J i).base)
    (hJ : WithSeminorms (fun i ↦ (J i).test)) (hi : IsProperMap ι) (hA : Continuous A)
    (hρ : Moderate A ρ) (hχ : ∀ g, ‖χ g‖ = 1) :
    Nonempty (Rapid μ M.δ M.elementary) := by
  obtain ⟨k,hk⟩ := P.volume (μ := μ) hp hi hA
  refine ⟨⟨height A,height_pos _,k,hk,?_⟩⟩
  intro r hr
  obtain ⟨s,c,_,hrc⟩ := Seminorm.bound_of_continuous hJ r hr
  obtain ⟨u,hu,hu₁,hu₂⟩ := MatrixTest.decay_of_induced P hp he hθ hc hF ha ev hv J hy s
  let p := s.sup (fun i ↦ (J i).p)
  have hp : Continuous p := Seminorm.continuous_finsetSup (fun i _ ↦ (J i).hp)
  obtain ⟨d,r₀,hr₀,h⟩ := hρ p hp
  refine ⟨d,c • r₀,u,continuous_const.mul hr₀,fun g x f ↦ ?_,hu₂⟩
  have h₀ : 0 ≤ r₀ x * height A g ^ d :=
    mul_nonneg (apply_nonneg _ _) (pow_nonneg (height_pos _ _).le _)
  have h₁ := mul_nonneg h₀ (hu g f)
  refine (hrc _).trans ?_
  change (c:ℝ) * _ ≤ (c:ℝ) * r₀ x * _ * _
  rw [mul_assoc (c:ℝ),mul_assoc (c:ℝ)]
  apply mul_le_mul_of_nonneg_left _ c.val_nonneg
  apply Seminorm.finset_sup_apply_le h₁
  intro i hi
  apply (J i).test_le _ h₁
  intro y
  rw [(J i).matched.eval,map_smul_eq_mul,norm_mul,hχ,one_mul,mul_comm]
  have hi' : (J i).p ≤ p := Finset.le_sup (f := fun i ↦ (J i).p) hi
  exact mul_le_mul ((hi' _).trans (h g x)) (hu₁ i hi g y f) (norm_nonneg _) h₀

end BMSZ.Analysis.OpenCell.Induction
