import CombUnipotent.Theory.JAMSCompactSeries

/-! # Integration of continuous positive forms over a compact set -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ.Theory.Paper.JAMS.RankTwo BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ.Theory.Paper.JAMS.PolarPath
open scoped Real ComplexConjugate
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Opposition
open scoped Matrix.Norms.Operator
open BMSZ.Theory.Paper.JAMS.Family
open MeasureTheory Filter Topology

theorem mean_pair_form {V : Type} [AddCommGroup V] [Module ℂ V] (b : V → V → ℂ) (ha : ∀ x y z, b x
    (y+z) = b x y + b x z) (hs : ∀ x (c : ℂ) y, b x (c • y) = c * b x y) (hh : ∀ x y, conj (b y x)
    = b x y) :
    ∃ B : Positive.Form V, ∀ x y, B x y = b x y := by
  let T : V → (V →ₗ[ℂ] ℂ) := fun x ↦
    { toFun := b x, map_add' := ha x, map_smul' := fun c y ↦ by simpa using hs x c y }
  refine ⟨{ toFun := T, map_add' := ?_, map_smul' := ?_ }, fun _ _ ↦ rfl⟩
  · intro x y
    apply LinearMap.ext
    intro z
    change b (x+y) z = b x z + b y z
    rw [← hh (x+y) z, ha, map_add, hh, hh]
  · intro c x
    apply LinearMap.ext
    intro z
    change b (c • x) z = conj c * b x z
    rw [← hh (c • x) z, hs, map_mul, hh]

theorem mean_pair_integral_bound {G : Type} [MeasurableSpace G] (μ : Measure G) (C : Set G) (f : G
    → ℂ) (b d : G → ℝ) (hb : IntegrableOn b C μ) (hd : IntegrableOn d C μ) (h : ∀ g, ‖f g‖ ≤ b g +
    d g) :
    ‖(∫ g in C, f g ∂μ)‖ ≤ (∫ g in C, b g ∂μ) + (∫ g in C, d g ∂μ) := by
  rw [← integral_add hb hd]
  exact norm_integral_le_of_norm_le (show Integrable (fun g ↦ b g + d g) (μ.restrict C) from Integrable.add hb hd) (Eventually.of_forall h)

theorem orbit_add_right {G : Type} [MeasurableSpace G] (μ : Measure G) (C : Set G) {V : Type}
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] (A : G → V →L[ℂ] V) {B : Positive.Form V} (h
    : ∀ x y, IntegrableOn (fun g ↦ B (A g x) (A g y)) C μ) (x y z : V) :
    meanPair μ C A B x (y+z) = meanPair μ C A B x y + meanPair μ C A B x z := by
  unfold meanPair
  simp only [map_add]
  exact integral_add (h x y) (h x z)

theorem orbit_conjugate {G : Type} [MeasurableSpace G] (μ : Measure G) (C : Set G) {V : Type}
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] (A : G → V →L[ℂ] V) {B : Positive.Form V}
    (hp : ∀ x, Positive.Nonnegative (B x x)) (x y : V) :
    conj (meanPair μ C A B y x) = meanPair μ C A B x y := by
  unfold meanPair
  rw [← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun g ↦ Positive.hermitian hp _ _)

theorem orbit_imaginary_part {G : Type} [MeasurableSpace G] (μ : Measure G) (C : Set G) {V : Type}
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] (A : G → V →L[ℂ] V) {B : Positive.Form V}
    (hp : ∀ x, Positive.Nonnegative (B x x)) (x : V) (hi : IntegrableOn (fun g ↦ B (A g x) (A g x))
    C μ) :
    (meanPair μ C A B x x).im = 0 := by
  unfold meanPair
  change RCLike.im (∫ g in C, B (A g x) (A g x) ∂μ) = 0
  rw [← integral_im hi]
  change (∫ g in C, (B (A g x) (A g x)).im ∂μ) = 0
  simp only [fun y ↦ (hp y).2, integral_zero]

theorem orbit_integrand {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [T2Space
    G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ] {C : Set G} (hC : IsCompact C) {V : Type}
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] (A : G → V →L[ℂ] V) (ha : ∀ x, Continuous
    fun g ↦ A g x) {B : Positive.Form V} (hc : Continuous fun z : V × V ↦ B z.1 z.2) (x y : V) :
    IntegrableOn (fun g ↦ B (A g x) (A g y)) C μ := by
  have h : Continuous (fun g ↦ B (A g x) (A g y)) := hc.comp ((ha x).prodMk (ha y))
  exact h.continuousOn.integrableOn_compact hC

theorem orbit_real_part {G : Type} [MeasurableSpace G] (μ : Measure G) (C : Set G) {V : Type}
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] (A : G → V →L[ℂ] V) {B : Positive.Form V} (x
    : V) (hi : IntegrableOn (fun g ↦ B (A g x) (A g x)) C μ) :
    (meanPair μ C A B x x).re = (∫ g in C, (B (A g x) (A g x)).re ∂μ) := by exact (integral_re hi).symm

theorem orbit_smul_right {G : Type} [MeasurableSpace G] (μ : Measure G) (C : Set G) {V : Type}
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] (A : G → V →L[ℂ] V) {B : Positive.Form V} (x
    : V) (c : ℂ) (y : V) :
    meanPair μ C A B x (c • y) = c * meanPair μ C A B x y := by
  unfold meanPair
  simp only [map_smul, smul_eq_mul]
  rw [integral_const_mul]

theorem positive_mixed_norm {V : Type} [AddCommGroup V] [Module ℂ V] {B : Positive.Form V} (hp : ∀
    x, Positive.Nonnegative (B x x)) (x y : V) :
    ‖B x y‖ ≤ (B x x).re + (B y y).re := by
  have hh := InnerProductSpace.Core.norm_inner_le_norm (𝕜 := ℂ) (c := Positive.preInner hp) x y
  change ‖B x y‖ ≤ Real.sqrt (B x x).re * Real.sqrt (B y y).re at hh
  apply hh.trans
  nlinarith only [sq_nonneg (Real.sqrt (B x x).re - Real.sqrt (B y y).re),
    Real.sq_sqrt (hp x).1, Real.sq_sqrt (hp y).1, (hp x).1, (hp y).1]

theorem mean_pair_positive {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [T2Space G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ] {C : Set G} (hC : IsCompact C)
    [μ.IsOpenPosMeasure] (f : G → ℝ) (hf : Continuous f) (h : ∀ g, 0 ≤ f g) (x : G) (hx : C ∈ 𝓝 x)
    (hp : 0 < f x) :
    0 < (∫ g in C, f g ∂μ) := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall h)
    (hf.continuousOn.integrableOn_compact hC)]
  apply μ.measure_pos_of_mem_nhds (x := x)
  apply inter_mem _ hx
  have hl : ∀ᶠ g in 𝓝 x, 0 < f g :=
    hf.continuousAt.eventually (Ioi_mem_nhds hp)
  exact hl.mono (fun g hg ↦ hg.ne')

end BMSZ.Theory.Paper.JAMS
