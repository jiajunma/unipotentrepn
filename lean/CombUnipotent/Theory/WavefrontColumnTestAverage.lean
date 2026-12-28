import CombUnipotent.Theory.WavefrontColumnTestChart
import CombUnipotent.Theory.WavefrontColumnIntegral

/-! # Invariance of all smooth orders under compact averaging -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open GoodIntegral.Directional GoodIntegral.Directional.Schwartz
open Filter Topology MeasureTheory BoundedContinuousFunction
open scoped Classical ContDiff

variable {G V A : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {B : G →* A} {u : V → G} {f : G → ℂ}
  (hu : Extension.Product {d | Direction d} u)
  (c : Extension.MatrixFrame B u) (hc : Continuous B)

variable {P : Type} [TopologicalSpace P] [MeasurableSpace P]
  [OpensMeasurableSpace P] [CompactSpace P] (dp : Measure P) [IsFiniteMeasure dp]
  {κ : P → ℂ} {a b : P → G}

theorem integrate_parameter {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {w : X → P → ℂ} (hκ : Continuous κ) (hw : Parameter w) :
    ContDiff ℝ ∞ (fun z ↦ ∫ p, κ p * w z p ∂dp) := by
  have hs : UniformSupport w :=
    fun _ ↦ ⟨Set.univ,isCompact_univ,Eventually.of_forall fun _ p hp ↦ (hp (Set.mem_univ p)).elim⟩
  obtain ⟨T,hT,eT⟩ := hw.uniform hs
  let L : P → (P →ᵇ ℂ) →L[ℂ] ℂ := evalCLM ℂ
  let I := probe dp L (fun g ↦ g.continuous) hκ (.of_compactSpace _)
  have h := (I.restrictScalars ℝ).contDiff.comp hT
  change ContDiff ℝ ∞ (fun z ↦ ∫ p, κ p * T z p ∂dp) at h
  simpa only [eT] using h

include hu c hc in
theorem Jets.average (hf : Jets f) (hκ : Continuous κ)
    (ha : Continuous a) (hb : Continuous b) :
    Jets (fun y ↦ ∫ p, κ p * f (a p * y * b p) ∂dp) := by
  apply (jets_iff_ordinary hu c hc).mpr
  intro g
  apply integrate_parameter dp hκ
  apply parameter hu c hc ((jets_iff_ordinary hu c hc).mp hf)
  exact ((Schwartz.Word.compact a ha).mul (chart_word hu P g)).mul (.compact b hb)

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
