import CombUnipotent.Theory.JAMSWeightedDerivative

/-! # Truncated integrability and the Fatou bound -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ.Theory.Paper.JAMS MeasureTheory Filter Topology

theorem mass_cut_nonneg {G : Type} (w : G → ℝ) (δ : ℝ) (g : G) :
    0 ≤ cutWeight w δ g := by exact le_max_right _ _

theorem mass_cut_square_le {G : Type} {w : G → ℝ} (hp : ∀ g, 0 < w g) {δ : ℝ} (hd : 0 < δ) (g : G)
    :
    cutWeight w δ g ^2 ≤ w g ^2 := by
  unfold cutWeight
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ hd.le) (hp g).le) 2

theorem mass_cut_square_limit {G : Type} {w : G → ℝ} (hp : ∀ g, 0 < w g) (b : G → ℝ) (g : G) :
    Tendsto (fun δ ↦ cutWeight w δ g ^ 2 * b g) (𝓝[>] (0:ℝ)) (𝓝 (w g ^ 2 * b g)) := by
  have h : Continuous (fun δ : ℝ ↦ max (w g - δ) 0 ^ 2 * b g) := by fun_prop
  apply tendsto_nhdsWithin_of_tendsto_nhds
  simpa only [cutWeight, sub_zero, max_eq_left (hp g).le] using h.tendsto (0 : ℝ)

theorem mass_cut_square_measurable  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup
    G] [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] {w : G → ℝ} (hw :
    Continuous w) {b : G → ℝ} (hb : Continuous b) (δ : ℝ) :
    Measurable (fun g ↦ cutWeight w δ g ^ 2 * b g) := by exact (((cut_continuous hw δ).pow 2).mul hb).measurable

theorem mass_integrable_of_bound {G : Type} [MeasurableSpace G] (μ : Measure G) {a : G → ℝ} {M : ℝ}
    (ha : Measurable a) (hn : ∀ g, 0 ≤ a g) (ht : 0 ≤ M) (hb : (∫⁻ g, ENNReal.ofReal (a g) ∂μ) ≤
    ENNReal.ofReal M) :
    Integrable a μ ∧ (∫ g, a g ∂μ) ≤ M := by
  have hn' : 0 ≤ᵐ[μ] a := ae_of_all _ hn
  refine ⟨⟨ha.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn').mpr
    (hb.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn' ha.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans (ENNReal.toReal_ofReal ht).le

theorem mass_integral_linear {G : Type} [MeasurableSpace G] (μ : Measure G) {f h : G → ℝ} (hf :
    Integrable f μ) (hh : Integrable h μ) (a c : ℝ) :
    (∫ g, a * f g + c * h g ∂μ) = a * (∫ g, f g ∂μ) + c * (∫ g, h g ∂μ) := by
  rw [integral_add (hf.const_mul a) (hh.const_mul c), integral_const_mul, integral_const_mul]

theorem mass_integral_nonneg {G : Type} [MeasurableSpace G] (μ : Measure G) (w : G → ℝ) {b : G → ℝ}
    (h0 : ∀ g, 0 ≤ b g) :
    0 ≤ (∫ g, w g ^2 * b g ∂μ) := by
  exact integral_nonneg (fun g ↦ mul_nonneg (sq_nonneg _) (h0 g))

theorem mass_integral_sum {G : Type} [MeasurableSpace G] (μ : Measure G) {p q : ℕ} (F : Fin p → Fin
    q → G → ℝ) (hf : ∀ i j, Integrable (F i j) μ) :
    (∫ g, ∑ i, ∑ j, F i j g ∂μ) = ∑ i, ∑ j, ∫ g, F i j g ∂μ := by
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hf i j))]
  exact Finset.sum_congr rfl (fun i _ ↦ integral_finsetSum _ (fun j _ ↦ hf i j))

theorem mass_cut_absolute_integrable  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup
    G] [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {w : G → ℝ} (hw : Continuous w) (hk : ∀ d
    : ℝ, 0 < d → IsCompact {g | d ≤ w g}) {δ : ℝ} (hd : 0 < δ) {u : G → ℝ} (hu : Continuous u) :
    Integrable (fun g ↦ cutWeight w δ g * w g * |u g|) μ := by
  simpa only [mul_assoc] using
    cut_integrable μ (u := fun g ↦ w g * |u g|) hw hk hd (hw.mul hu.abs)

theorem mass_cut_integral_le  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {w : G → ℝ} (hw : Continuous w) (hp : ∀ g,
    0 < w g) (hk : ∀ d : ℝ, 0 < d → IsCompact {g | d ≤ w g}) {δ : ℝ} (hd : 0 < δ) {b : G → ℝ} (hb :
    Continuous b) (h0 : ∀ g, 0 ≤ b g) (hi : Integrable (fun g ↦ w g ^ 2 * b g) μ) :
    (∫ g, cutWeight w δ g ^2 * b g ∂μ) ≤ (∫ g, w g ^2 * b g ∂μ) := by
  have hc : Integrable (fun g ↦ cutWeight w δ g ^ 2 * b g) μ := by
    simpa only [pow_two, mul_assoc] using
      cut_integrable μ (u := fun g ↦ cutWeight w δ g * b g) hw hk hd
        ((cut_continuous hw δ).mul hb)
  apply integral_mono hc hi
  intro g
  change max (w g - δ) 0 ^ 2 * b g ≤ w g ^ 2 * b g
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (le_max_right _ _)
      (max_le (sub_le_self _ hd.le) (hp g).le) 2) (h0 g)

theorem mass_cut_square_integrable  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup
    G] [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {w : G → ℝ} (hw : Continuous w) (hk : ∀ d
    : ℝ, 0 < d → IsCompact {g | d ≤ w g}) {δ : ℝ} (hd : 0 < δ) {b : G → ℝ} (hb : Continuous b) :
    Integrable (fun g ↦ cutWeight w δ g ^ 2 * b g) μ := by
  simpa only [pow_two, mul_assoc] using
    cut_integrable μ (u := fun g ↦ cutWeight w δ g * b g) hw hk hd
      ((cut_continuous hw δ).mul hb)

theorem mass_fatou_bound {G : Type} [MeasurableSpace G] (μ : Measure G) {f : ℝ → G → ℝ} {a : G → ℝ}
    {M : ℝ} (hn : ∀ δ, 0 < δ → ∀ g, 0 ≤ f δ g) (hi : ∀ δ, 0 < δ → Integrable (f δ) μ) (hm : ∀ δ,
    Measurable (f δ)) (hb : ∀ δ, 0 < δ → (∫ g, f δ g ∂μ) ≤ M) (hf : ∀ g, Tendsto (fun δ ↦ f δ g)
    (𝓝[>] (0:ℝ)) (𝓝 (a g))) :
    (∫⁻ g, ENNReal.ofReal (a g) ∂μ) ≤ ENNReal.ofReal M := by
  have he (g : G) : liminf (fun δ ↦ ENNReal.ofReal (f δ g)) (𝓝[>] (0:ℝ)) =
      ENNReal.ofReal (a g) :=
    ((ENNReal.continuous_ofReal.tendsto _).comp (hf g)).liminf_eq
  have hL := lintegral_liminf_le (μ := μ) (u := 𝓝[>] (0:ℝ))
    (f := fun δ g ↦ ENNReal.ofReal (f δ g)) (fun δ ↦ (hm δ).ennreal_ofReal)
  simp only [he] at hL
  apply hL.trans
  refine liminf_le_of_frequently_le ?_
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with δ hd
  rw [← ofReal_integral_eq_lintegral_ofReal (hi δ hd) (ae_of_all _ (hn δ hd))]
  exact ENNReal.ofReal_le_ofReal (hb δ hd)

end BMSZ.Theory.Paper.JAMS
