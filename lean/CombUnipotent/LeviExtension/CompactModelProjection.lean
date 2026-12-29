import CombUnipotent.LeviExtension.CompactModelAverage
import CombUnipotent.Analysis.IntegralGradedAverages

/-! # Projecting an arbitrary linear lift to a compact intertwiner -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis.OpenCell.Frechet MeasureTheory
open scoped Classical

variable {K V W : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
    [PolynormableSpace ℂ W]

/-- Matrix coefficients of the finite test are continuous. This form
avoids choosing a topology on a translation span inside a function space. -/
def continuousTest (T : K →* Module.End ℂ V) : Prop :=
  ∀ v (l : V →ₗ[ℂ] ℂ), Continuous fun k ↦ l (T k v)

theorem continuous_projection
    (R : K →* (W →L[ℂ] W)) (T : K →* Module.End ℂ V) (a : V →ₗ[ℂ] W)
    (hr : ∀ w, Continuous fun k ↦ R k w)
    (ht : continuousTest T) (v : V) :
    Continuous fun k ↦ R k (a (T k⁻¹ v)) := by
  simp_rw [chart_orbit_expansion R T a]
  apply continuous_finsetSum
  intro i _
  let b := Module.finBasis ℂ V
  exact chart_coordinate_continuous R T a hr ht (b.coord i) v (b i)

variable [T2Space W] [CompleteSpace W] [FirstCountableTopology W]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

/-- Averaging over the actual compact group of the chart. There is no
choice of a splitting of the covering homomorphism or of a Haar mass. -/
theorem project_intertwiner
    (R : K →* (W →L[ℂ] W)) (T : K →* Module.End ℂ V) (a : V →ₗ[ℂ] W)
    (hr : ∀ w, Continuous fun k ↦ R k w) (ht : continuousTest T)
    (dk : Measure K) [IsFiniteMeasure dk] [dk.IsMulLeftInvariant] :
    ∃ p : V →ₗ[ℂ] W, (∀ k v, p (T k v) = R k (p v)) ∧
      ∀ v, Represents dk (fun k ↦ R k (a (T k⁻¹ v))) (p v) := by
  let : (uniformity W).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  let : PseudoMetricSpace W := UniformSpace.pseudoMetricSpace W
  let : SeparatingDual ℂ W := Analysis.SectionTen.Moment.separating
  have h (v : V) : SummableIn dk (fun k ↦ R k (a (T k⁻¹ v))) :=
    SummableIn.of_compact (continuous_projection R T a hr ht v)
      (HasCompactSupport.of_compactSpace _)
  let u (v : V) := (h v).integral
  have he (v : V) : Represents dk (fun k ↦ R k (a (T k⁻¹ v))) (u v) :=
    (h v).represents
  let p : V →ₗ[ℂ] W :=
    { toFun := u
      map_add' := chart_average_add R T a dk u he
      map_smul' := chart_average_smul R T a dk u he }
  exact ⟨p,chart_average_intertwines R T a dk u he (chart_translate_average R T a),he⟩

end BMSZ.Theory.LeviExtension
