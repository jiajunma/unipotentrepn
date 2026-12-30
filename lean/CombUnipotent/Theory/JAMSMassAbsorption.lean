import CombUnipotent.Theory.JAMSMassBalance

/-! # Bounds for the two measured derivatives -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Minimal BMSZ.Theory.Paper.JAMS.RankTwo
open MeasureTheory Filter Topology
open scoped ComplexConjugate
open BMSZ.Theory.Paper.JAMS.Highest

theorem mass_absorb_integral  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {w : G → ℝ} (hw : Continuous w) (hp : ∀ g,
    0 < w g) (hk : ∀ d : ℝ, 0 < d → IsCompact {g | d ≤ w g}) {δ : ℝ} (hd : 0 < δ) {V : Type}
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ
    V] {B : Positive.Form V} (hc : Continuous fun z : V × V ↦ B z.1 z.2) (hb : ∀ x,
    Positive.Nonnegative (B x x)) {u : G → V} (hu : Continuous u) (F : Module.End ℂ V) (hF :
    Continuous F) (N : ℝ) (C : ℝ) (hi : MassFinite μ w B u) (h : ∀ g, 2*C*N * (cutWeight w δ g * w
    g * |(massMixed B F u g).re| + cutWeight w δ g * w g * |(massMixed B F u g).im|) ≤ 4*C^2*N^2 *
    (w g ^ 2 * massDiagonal B u g) + cutWeight w δ g ^ 2 * massDiagonal B (F ∘ u) g) :
    2*C*N * ((∫ g, cutWeight w δ g * w g * |(massMixed B F u g).re| ∂μ)+(∫ g, cutWeight w δ g *
      w g * |(massMixed B F u g).im| ∂μ)) ≤ 4*C^2*N^2*massTotal μ w B u + massTotal μ (cutWeight
      w δ) B (F ∘ u) := by
  have hm := mass_mixed_continuous hc F hF hu
  have ha := mass_cut_absolute_integrable μ hw hk hd (Complex.continuous_re.comp hm)
  have hb' := mass_cut_absolute_integrable μ hw hk hd (Complex.continuous_im.comp hm)
  have hz := mass_cut_square_integrable μ hw hk hd (mass_diagonal_continuous hc (hF.comp hu))
  exact mass_integrate_young μ _ _ _ _ N C ha hb' hi hz h

theorem mass_difference_absorb {G : Type} [MeasurableSpace G] (μ : Measure G) {V : Type}
    [AddCommGroup V] [Module ℂ V] (B : Positive.Form V) (u : G → V) (R F : Module.End ℂ V) (w : G →
    ℝ) (δ N C : ℝ) (hN : 0 ≤ N) (hR : |(∫ g, cutWeight w δ g ^ 2 * (massVelocity B F (R+F) u g).re
    ∂μ)| ≤ 2*C*(∫ g, cutWeight w δ g * w g * |(massMixed B F u g).re| ∂μ)) (hI : |(∫ g, cutWeight w
    δ g ^ 2 * (massVelocity B F (Complex.I • (R-F)) u g).im ∂μ)| ≤ 2*C*(∫ g, cutWeight w δ g * w g
    * |(massMixed B F u g).im| ∂μ)) (hY : 2*C*N * ((∫ g, cutWeight w δ g * w g * |(massMixed B F u
    g).re| ∂μ)+(∫ g, cutWeight w δ g * w g * |(massMixed B F u g).im| ∂μ)) ≤ 4*C^2*N^2*massTotal μ
    w B u + massTotal μ (cutWeight w δ) B (F ∘ u)) (he : (∫ g, cutWeight w δ g^2 * massDifference N
    B R F u g ∂μ) = N * ((∫ g, cutWeight w δ g ^ 2 * (massVelocity B F (R+F) u g).re ∂μ) + (∫ g,
    cutWeight w δ g ^ 2 * (massVelocity B F (Complex.I • (R-F)) u g).im ∂μ)) - massTotal μ
    (cutWeight w δ) B (F ∘ u)) :
    (∫ g, cutWeight w δ g^2 * massDifference N B R F u g ∂μ) ≤ 4*C^2*N^2 * massTotal μ w B u := by
  rw [he]
  exact mass_combine_derivatives hN hR hI hY

theorem mass_difference_continuous {G : Type} [TopologicalSpace G] {V : Type} [AddCommGroup V]
    [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] {B :
    Positive.Form V} (hc : Continuous fun z : V × V ↦ B z.1 z.2) {u : G → V} (hu : Continuous u) (R
    F : Module.End ℂ V) (hR : Continuous R) (hF : Continuous F) (N : ℝ) :
    Continuous (massDifference N B R F u) := by
  have hr := Complex.continuous_re.comp (mass_velocity_continuous hc F (R + F) hF (mass_line_add R F hR hF) hu)
  have hi := Complex.continuous_im.comp (mass_velocity_continuous hc F (Complex.I • (R - F)) hF (mass_line_sub R F hR hF) hu)
  exact (continuous_const.mul (hr.add hi)).sub (mass_diagonal_continuous hc (hF.comp hu))

theorem mass_difference_integral  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {w : G → ℝ} (hw : Continuous w) (hp : ∀ g,
    0 < w g) (hk : ∀ d : ℝ, 0 < d → IsCompact {g | d ≤ w g}) {δ : ℝ} (hd : 0 < δ) {V : Type}
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ
    V] {B : Positive.Form V} (hc : Continuous fun z : V × V ↦ B z.1 z.2) (hb : ∀ x,
    Positive.Nonnegative (B x x)) {u : G → V} (hu : Continuous u) (R F : Module.End ℂ V) (hR :
    Continuous R) (hF : Continuous F) (N : ℝ) :
    (∫ g, cutWeight w δ g^2 * massDifference N B R F u g ∂μ) = N * ((∫ g, cutWeight w δ g ^ 2 *
      (massVelocity B F (R+F) u g).re ∂μ) + (∫ g, cutWeight w δ g ^ 2 * (massVelocity B F
      (Complex.I • (R-F)) u g).im ∂μ)) - massTotal μ (cutWeight w δ) B (F ∘ u) := by
  have hr := Complex.continuous_re.comp (mass_velocity_continuous hc F (R+F) hF (mass_line_add R F hR hF) hu)
  have hi := Complex.continuous_im.comp (mass_velocity_continuous hc F (Complex.I • (R-F)) hF (mass_line_sub R F hR hF) hu)
  exact mass_cut_combination μ (fun g ↦ (massVelocity B F (R+F) u g).re)
    (fun g ↦ (massVelocity B F (Complex.I • (R-F)) u g).im)
    (massDiagonal B (F ∘ u)) (cutWeight w δ) N
    (mass_cut_square_integrable μ hw hk hd hr) (mass_cut_square_integrable μ hw hk hd hi)
    (mass_cut_square_integrable μ hw hk hd (mass_diagonal_continuous hc (hF.comp hu)))

theorem mass_finite_cut  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {w : G → ℝ} (hw : Continuous w) (hp : ∀ g,
    0 < w g) (hk : ∀ d : ℝ, 0 < d → IsCompact {g | d ≤ w g}) {δ : ℝ} (hd : 0 < δ) {V : Type}
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ
    V] {B : Positive.Form V} (hc : Continuous fun z : V × V ↦ B z.1 z.2) {u : G → V} (hu :
    Continuous u) :
    MassFinite μ (cutWeight w δ) B u := by
  exact mass_cut_square_integrable μ hw hk hd (mass_diagonal_continuous hc hu)

theorem mass_pointwise_young {G : Type} {V : Type} [AddCommGroup V] [Module ℂ V] (B : Positive.Form
    V) (hb : ∀ x, Positive.Nonnegative (B x x)) (u : G → V) (F : Module.End ℂ V) (N C : ℝ) (w s : G
    → ℝ) (g : G) :
    2*C*N * (s g * w g * |(massMixed B F u g).re| + s g * w g * |(massMixed B F u g).im|) ≤
      4*C^2*N^2 * (w g ^ 2 * massDiagonal B u g) + s g ^ 2 * massDiagonal B (F ∘ u) g := by
  unfold massMixed massDiagonal
  simp only [Function.comp_apply]
  linarith only [mass_young_pair B hb (u g) (F (u g)) (2*C*N*w g) (s g)]

theorem mass_total_le  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {w : G → ℝ} (hw : Continuous w) (hp : ∀ g,
    0 < w g) (hk : ∀ d : ℝ, 0 < d → IsCompact {g | d ≤ w g}) {δ : ℝ} (hd : 0 < δ) {V : Type}
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ
    V] {B : Positive.Form V} (hc : Continuous fun z : V × V ↦ B z.1 z.2) (hb : ∀ x,
    Positive.Nonnegative (B x x)) {u : G → V} (hu : Continuous u) (hi : MassFinite μ w B u) :
    massTotal μ (cutWeight w δ) B u ≤ massTotal μ w B u := by
  exact mass_cut_integral_le μ hw hp hk hd (mass_diagonal_continuous hc hu) (mass_diagonal_nonneg hb u) hi

theorem mass_total_nonnegative {G : Type} [MeasurableSpace G] (μ : Measure G) {V : Type}
    [AddCommGroup V] [Module ℂ V] (w : G → ℝ) {B : Positive.Form V} (hb : ∀ x, Positive.Nonnegative
    (B x x)) (u : G → V) :
    0 ≤ massTotal μ w B u := by
  unfold massTotal
  exact integral_nonneg fun g ↦ mul_nonneg (sq_nonneg _) (mass_diagonal_nonneg hb u g)

theorem mass_weighted_imag {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {w : G → ℝ} (hw : Continuous w) (hp : ∀ g,
    0 < w g) (hk : ∀ d : ℝ, 0 < d → IsCompact {g | d ≤ w g}) {δ : ℝ} (hd : 0 < δ) {C : ℝ} (hC : 0 ≤
    C) {X : Action G} (ho : ∀ v, Continuous fun g ↦ X.act g v) {B : Positive.Form X.V} (hc :
    Continuous fun z : X.V × X.V ↦ B z.1 z.2) (hb : ∀ x, Positive.Nonnegative (B x x)) {F :
    Module.End ℂ X.V} (hF : Continuous F) {H : Module.End ℂ X.V} (hH : Continuous H) (hl : MassLine
    X w C H) (v : X.V) :
    |(∫ g, cutWeight w δ g ^ 2 * (massVelocity B F H (fun g ↦ X.act g v) g).im ∂μ)| ≤ 2 * C * (∫
      g, cutWeight w δ g * w g * |(massMixed B F (fun g ↦ X.act g v) g).im| ∂μ) := by
  obtain ⟨h, hh, hf, hrel⟩ := hl
  have hu : Continuous (fun g ↦ (massMixed B F (fun g ↦ X.act g v) g).im) :=
    Complex.continuous_im.comp (mass_mixed_continuous hc F hF (ho v))
  have hv : Continuous (fun g ↦ (massVelocity B F H (fun g ↦ X.act g v) g).im) :=
    Complex.continuous_im.comp (mass_velocity_continuous hc F H hF hH (ho v))
  exact weighted_haar_derivative μ hh.cont hh.zero (mass_line_inverse hh) hu hv
    (fun t g ↦ mass_derivative_imag (mass_orbit_derivative ho hc hb hF hh hf v t g))
    hw hp hk hC hrel hd

theorem mass_weighted_real {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {w : G → ℝ} (hw : Continuous w) (hp : ∀ g,
    0 < w g) (hk : ∀ d : ℝ, 0 < d → IsCompact {g | d ≤ w g}) {δ : ℝ} (hd : 0 < δ) {C : ℝ} (hC : 0 ≤
    C) {X : Action G} (ho : ∀ v, Continuous fun g ↦ X.act g v) {B : Positive.Form X.V} (hc :
    Continuous fun z : X.V × X.V ↦ B z.1 z.2) (hb : ∀ x, Positive.Nonnegative (B x x)) {F :
    Module.End ℂ X.V} (hF : Continuous F) {H : Module.End ℂ X.V} (hH : Continuous H) (hl : MassLine
    X w C H) (v : X.V) :
    |(∫ g, cutWeight w δ g ^ 2 * (massVelocity B F H (fun g ↦ X.act g v) g).re ∂μ)| ≤ 2 * C * (∫
      g, cutWeight w δ g * w g * |(massMixed B F (fun g ↦ X.act g v) g).re| ∂μ) := by
  obtain ⟨h, hh, hf, hrel⟩ := hl
  have hu : Continuous (fun g ↦ (massMixed B F (fun g ↦ X.act g v) g).re) :=
    Complex.continuous_re.comp (mass_mixed_continuous hc F hF (ho v))
  have hv : Continuous (fun g ↦ (massVelocity B F H (fun g ↦ X.act g v) g).re) :=
    Complex.continuous_re.comp (mass_velocity_continuous hc F H hF hH (ho v))
  exact weighted_haar_derivative μ hh.cont hh.zero (mass_line_inverse hh) hu hv
    (fun t g ↦ mass_derivative_real (mass_orbit_derivative ho hc hb hF hh hf v t g))
    hw hp hk hC hrel hd

end BMSZ.Theory.Paper.JAMS
