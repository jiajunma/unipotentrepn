import CombUnipotent.Theory.GoodIntegralOscillatorTranspose
import CombUnipotent.Theory.GoodIntegralPlaneNative

/-! # Joint continuity from pointwise continuity along real directions -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Filter Topology

namespace Relation

open Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [UniformSpace X] [IsUniformAddGroup X]
  [PolynormableSpace ℂ X] [BaireSpace X]

theorem joint (T : ℝ → X →L[ℂ] X) (h : ∀ x, Continuous fun t ↦ T t x) :
    Continuous fun z : ℝ × X ↦ T z.1 z.2 := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨K,hK,hz,_⟩ := exists_compact_subset isOpen_univ (Set.mem_univ z.1)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f : K → X →L[ℂ] X := fun t ↦ T t.val
  have he : UniformEquicontinuous (DFunLike.coe ∘ f) :=
    PolynormableSpace.banach_steinhaus fun x ↦
      (isCompact_range ((h x).comp continuous_subtypeVal)).isVonNBounded ℂ
  have ht : Tendsto (fun w : ℝ × X ↦ T w.1 z.2) (𝓝 z) (𝓝 (T z.1 z.2)) :=
    ((h _).comp continuous_fst).continuousAt
  apply ht.congr_uniformity
  intro U hU
  have hm : ∀ᶠ w : ℝ × X in 𝓝 z, w.1 ∈ K :=
    (continuous_fst.tendsto z).eventually (mem_interior_iff_mem_nhds.mp hz)
  change ∀ᶠ w : ℝ × X in 𝓝 z, (T w.1 z.2,T w.1 w.2) ∈ U
  filter_upwards [hm,(continuous_snd.tendsto z).eventually (he.equicontinuous z.2 U hU)]
    with w hw h'
  exact h' ⟨_,hw⟩

variable {K : Type} [TopologicalSpace K] [Group K] [IsTopologicalGroup K]
  (π : K →* (X →L[ℂ] X))
  (ht : ∀ d, Direction d → ∀ x, Continuous fun t ↦ π (d t) x)
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

include ht in
omit [IsTopologicalGroup K] in
theorem word {u : E → K} (h : Extension.Product {d | Direction d} u)
    (v : E → X) (hv : Continuous v) : Continuous fun z ↦ π (u z) (v z) := by
  induction h generalizing v with
  | unit =>
    simp only [map_one]
    exact hv
  | @step w _ d hd _ a ih =>
    have hh := joint (fun t ↦ π (d t)) (ht d hd)
    simp only [map_mul]
    exact ih _ (hh.comp (a.continuous.prodMk hv))

end Relation
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
