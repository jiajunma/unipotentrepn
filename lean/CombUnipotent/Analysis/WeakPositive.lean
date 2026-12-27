import CombUnipotent.Analysis.WeakApprox

/-! # The integrable product criterion of Lemma 6.16 -/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory Filter Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {dg : Measure G} [dg.IsHaarMeasure]
  {K : Subgroup G} [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {dk : Measure K} [IsProbabilityMeasure dk] {Ξ : G → ℝ}
  {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] {τ : Action G Q}
  {r : ℕ}
  {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P]

theorem nonnegative_limit {z : ℕ → ℂ} {w : ℂ} (h : Tendsto z atTop (𝓝 w))
    (hz : ∀ n, Nonnegative (z n)) : Nonnegative w := by
  have hc : IsClosed {u : ℂ | Nonnegative u} :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_eq Complex.continuous_im continuous_const)
  exact hc.mem_of_tendsto h (Eventually.of_forall hz)

/-- Joint measurability of the approximating family is unnecessary.
The pointwise limit of this sequence of integrable functions is measurable. -/
theorem nonnegative_dominated {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {F : ℕ → Y → ℂ} {f : Y → ℂ} {b : Y → ℝ} (hb : Integrable b μ)
    (hF : ∀ n, Integrable (F n) μ) (hm : ∀ n g, ‖F n g‖ ≤ b g)
    (ht : ∀ g, Tendsto (fun n ↦ F n g) atTop (𝓝 (f g)))
    (hp : ∀ n, Nonnegative (∫ g, F n g ∂μ)) :
    Integrable f μ ∧ Nonnegative (∫ g, f g ∂μ) := by
  have h := fun n ↦ (hF n).aestronglyMeasurable
  constructor
  · exact hb.mono' (aestronglyMeasurable_of_tendsto_ae atTop h (ae_of_all _ ht))
      (ae_of_all _ fun g ↦ le_of_tendsto (ht g).norm (Eventually.of_forall fun n ↦ hm n g))
  · exact nonnegative_limit (tendsto_integral_of_dominated_convergence b h hb
      (fun n ↦ ae_of_all _ (hm n)) (ae_of_all _ ht)) hp

variable [CompleteSpace P] [CompleteSpace Q] [dk.IsOpenPosMeasure] [dg.IsInvInvariant]
  {π : Action G P}

omit [CompleteSpace Q] [dk.IsOpenPosMeasure] in

/-- Simultaneous summation precedes the passage to the limit, so positivity
uses exactly the same approximating vectors as the domination argument. -/
theorem XiFormula.hls_family (X : XiFormula dk Ξ) (hπ : ∀ z, Continuous fun g ↦ π g z)
    (hτ : ∀ z, Continuous fun g ↦ τ g z) (hw : WeakRegular dg τ)
    (u : Fin r → P) (v : Fin r → Q) (κ : Fin r → C(K,ℂ))
    (hi : ∀ i j, Integrable (fun g ↦ coeff π (u i) (u j) g * (Ξ g : ℂ)) dg) :
    Integrable (fun g ↦ ∑ i, ∑ j, coeff π (u i) (u j) g *
      kAverage dk (κ i) (κ j) (coeff τ (v i) (v j)) g) dg ∧
    Nonnegative (∫ g, ∑ i, ∑ j, coeff π (u i) (u j) g *
      kAverage dk (κ i) (κ j) (coeff τ (v i) (v j)) g ∂dg) := by
  obtain ⟨R,hR,hB⟩ := hw.approx_kernel X hτ v κ
  choose B hB₀ hB using hB
  let F (n : ℕ) (g : G) := ∑ i, ∑ j, coeff π (u i) (u j) g * (R n).entry dg i j g
  let b (g : G) := ∑ i, ∑ j, B i j * ‖coeff π (u i) (u j) g * (Ξ g : ℂ)‖
  have hb : Integrable b dg := by
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hi i j).norm.const_mul _
  have hm (n : ℕ) (g : G) : ‖F n g‖ ≤ b g := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (X.pos g).le]
    exact (mul_le_mul_of_nonneg_left (hB i j n g) (norm_nonneg _)).trans_eq
      (by ring)
  have ht (g : G) : Tendsto (fun n ↦ F n g) atTop (𝓝 (∑ i, ∑ j,
      coeff π (u i) (u j) g * kAverage dk (κ i) (κ j) (coeff τ (v i) (v j)) g)) := by
    exact tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
      (hR i j g).const_mul _
  have hF (n : ℕ) : Integrable (F n) dg :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (R n).integrable dg π hπ _ _ i j
  exact nonnegative_dominated hb hF hm ht (fun n ↦ (R n).gram dg π hπ u)

theorem XiFormula.hls (X : XiFormula dk Ξ) (hπ : ∀ z, Continuous fun g ↦ π g z)
    (hτ : ∀ z, Continuous fun g ↦ τ g z) :
    HLS11 dg K π τ (fun g ↦ (Ξ g : ℂ)) (WeakRegular dg τ) := by
  intro hw r u v hv hi
  obtain ⟨κ,hκ⟩ := reproduce τ hτ dk v hv
  have he (i j : Fin r) (g : G) :
      kAverage dk (κ i) (κ j) (coeff τ (v i) (v j)) g = coeff τ (v i) (v j) g :=
    (coeff_smoothK dk _ _ hτ (hκ i) (hκ j) g).symm
  unfold gram
  simpa only [he] using X.hls_family hπ hτ hw u v κ hi

end BMSZ.Analysis.Positive
