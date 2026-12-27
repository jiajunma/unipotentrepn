import CombUnipotent.Analysis.WeakSmoothKernel

/-!
# Removing compact smoothing under a uniform majorant on each double coset

The kernels have mass one, so domination uses the hypotheses on the original
coefficients and does not depend on the suprema of the shrinking kernels.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory Filter Topology

namespace Kernel
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] {K : Subgroup G}
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {dk : Measure K} [IsFiniteMeasure dk] (a : Kernel dk)

theorem average_eq {f : G → ℂ} (hf : Continuous f) (g : G) :
    kAverage dk a.toComplex a.toComplex f g =
      a.average (fun p : K × K ↦ f ((p.1 : G)⁻¹ * g * p.2)) := by
  rw [kAverage_prod dk _ _ hf]
  apply integral_congr_ae
  filter_upwards with p
  simp only [kKernel,toComplex,ContinuousMap.coe_mk,Complex.star_def,
    Complex.conj_ofReal,density,Complex.ofReal_mul]

theorem majorize {f : G → ℂ} (hf : Continuous f) (g : G) (z : ℂ) {b : ℝ}
    (hb : ∀ k l : K, ‖z * f ((k : G)⁻¹ * g * l)‖ ≤ b) :
    ‖z * kAverage dk a.toComplex a.toComplex f g‖ ≤ b := by
  have he : z * kAverage dk a.toComplex a.toComplex f g =
      a.average (fun p : K × K ↦ z * f ((p.1 : G)⁻¹ * g * p.2)) := by
    rw [a.average_eq hf,average,average,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with p
    ring
  rw [he]
  have : SecondCountableTopology K :=
    TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  exact a.bound fun p _ _ ↦ hb _ _

theorem limit [T2Space G] [dk.IsOpenPosMeasure] :
    ∃ a : ℕ → Kernel dk, ∀ f : G → ℂ, Continuous f → ∀ g,
      Tendsto (fun n ↦ kAverage dk (a n).toComplex (a n).toComplex f g)
        atTop (𝓝 (f g)) := by
  have : SecondCountableTopology K :=
    TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  obtain ⟨a,ha⟩ := approximation dk (1 : K)
  refine ⟨a,fun f hf g ↦ ?_⟩
  simp_rw [average_eq _ hf]
  simpa using ha (fun p : K × K ↦ f ((p.1 : G)⁻¹ * g * p.2)) (by fun_prop)

end Kernel

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {dg : Measure G} [dg.IsHaarMeasure]
  {K : Subgroup G} [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {dk : Measure K} [IsProbabilityMeasure dk] {Ξ : G → ℝ}
  {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] {τ : Action G Q}
  {r : ℕ}
  {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P]
  [CompleteSpace P] [dg.IsInvInvariant] {π : Action G P}

/-- A uniform integrable bound on each translated product suffices
for positivity on arbitrary vectors of the second action. -/
theorem XiFormula.hls_unaveraged [dk.IsOpenPosMeasure]
    (X : XiFormula dk Ξ) (hπ : ∀ z, Continuous fun g ↦ π g z)
    (hτ : ∀ z, Continuous fun g ↦ τ g z) (hw : WeakRegular dg τ)
    (u : Fin r → P) (v : Fin r → Q)
    (hi : ∀ i j, Integrable (fun g ↦ coeff π (u i) (u j) g * (Ξ g : ℂ)) dg)
    (hb : ∀ i j, ∃ b : G → ℝ, Integrable b dg ∧ ∀ g, ∀ k l : K,
      ‖coeff π (u i) (u j) g * coeff τ (v i) (v j) ((k : G)⁻¹ * g * l)‖ ≤ b g) :
    Integrable (gram π τ u v) dg ∧ Nonnegative (∫ g, gram π τ u v g ∂dg) := by
  choose b hbi hbm using hb
  obtain ⟨a,ha⟩ := Kernel.limit (dk := dk)
  have hc (i j : Fin r) : Continuous (coeff τ (v i) (v j)) :=
    continuous_const.inner (hτ (v j))
  have h (n : ℕ) := X.hls_smooth hπ hτ hw u v (a n).toComplex hi
  have hB : Integrable (fun g ↦ ∑ i, ∑ j, b i j g) dg :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hbi i j
  refine nonnegative_dominated hB (fun n ↦ (h n).1) ?_ ?_ (fun n ↦ (h n).2)
  · intro n g
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    exact (a n).majorize (hc i j) g _ (hbm i j g)
  · intro g
    exact tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
      (ha _ (hc i j) g).const_mul _

end BMSZ.Analysis.Positive
