import CombUnipotent.Analysis.OpenCellClosureTensorModel
import CombUnipotent.Analysis.QuotientDualMultiplicity

/-! # From irreducible compact multiplicities and smooth inducing data to Lemma 7.8 -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Closure
open scoped InnerProductSpace
variable {H D A : Type*} [Group H]
  [AddCommGroup D] [Module ℂ D] [UniformSpace D] [IsUniformAddGroup D]
  [AddCommGroup A] [Module ℂ A] [UniformSpace A] [IsUniformAddGroup A]
variable {K Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  [Group K] [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  {dk : Measure K} [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] [dk.IsMulRightInvariant]
  {i : K →* H} {j : A →L[ℂ] Q} {v : D →L⋆[ℂ] Q}
  {B : Pairing D A} {P : Set (ℝ → K)} {V : Set (ℝ → H)}
  {π : H →* D →L[ℂ] D} {σ : H → A →L[ℂ] A}
  [PolynormableSpace ℂ D] [FirstCountableTopology D] [CompleteSpace D]

omit [IsUniformAddGroup A] in
theorem Small.of_regular
    (b : QuotientDual.Paired π σ B) (m : MetricPair i σ B j v)
    (d : SmoothTopology (π ∘ i) P (normD v)) (a : SmoothTopology σ V (normA j))
    (hp : ∀ p ∈ P, (i ∘ p) ∈ V) (hn : ∀ p ∈ P, (fun t ↦ (i (p t))⁻¹) ∈ V)
    (hσ : Regular i V σ) (hπ : ∀ x, Continuous fun k ↦ π (i k) x)
    (hm : QuotientDual.IrreducibleMultiplicity i π)
    (hs : (Kernels.algebra (K := K)).SeparatesPoints) :
    Small dk i π σ B P V j v := by
  have hd (x) : Continuous fun k ↦ π (i k)⁻¹ x := by
    simpa only [Function.comp_def,map_inv] using (hπ x).comp continuous_inv
  refine ⟨b,m,d,a,fun p h y L ↦ (hσ.smooth p h y L).of_le (by simp),hp,hn,
    hσ.compact,fun x ↦ ?_,fun x ↦ ?_,?_,hs⟩
  · simpa only [Function.comp_def,map_inv] using (hσ.compact x).comp continuous_inv
  · simpa only [map_one,inv_one] using hσ.one x
  · exact finite_rank i π b ((finiteMultiplicity_iff i π dk).mpr hm) hd
      (accepts_compact (i := fun k ↦ (i k)⁻¹) hd)

end Closure
end BMSZ.Analysis.OpenCell
