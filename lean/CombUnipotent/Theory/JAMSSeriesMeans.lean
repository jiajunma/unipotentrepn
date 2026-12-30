import CombUnipotent.Theory.JAMSSeriesIntegral
import CombUnipotent.Theory.JAMSSeriesContinuity
import CombUnipotent.Theory.JAMSSeriesSums
import CombUnipotent.Theory.JAMSSeriesCancellation

/-! # Continuous positive forms obtained by integration -/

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

theorem series_finite_integral {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [T2Space G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ] {C : Set G} (hC : IsCompact C) {V :
    Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] (A : G → V →L[ℂ] V) (ha : ∀ x,
    Continuous fun g ↦ A g x) (B : ℕ → Positive.Form V) (hc : ∀ n, Continuous fun z : V × V ↦ B n
    z.1 z.2) (D : ℕ → Positive.Form V) (he : ∀ n x y, D n x y = meanPair μ C A (B n) x y) (n : ℕ)
    (x y : V) :
    levelSum D n x y = meanPair μ C A (levelSum B n) x y := by
  unfold meanPair
  simp only [level_sum_value, he, meanPair]
  exact (integral_finsetSum (Finset.range (n+1)) (f := fun k g ↦ B k (A g x) (A g y)) (μ := μ.restrict C)
    (fun k _ ↦ orbit_integrand μ hC A ha (hc k) x y)).symm

theorem series_mean_continuous {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [T2Space G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ] {C : Set G} (hC : IsCompact C)
    [LocallyCompactSpace G] {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [FirstCountableTopology V] (A : G → V →L[ℂ] V) (h : Continuous fun z : V × G ↦ A z.2 z.1) {B :
    Positive.Form V} (hc : Continuous fun z : V × V ↦ B z.1 z.2) :
    Continuous (fun p : V × V ↦ meanPair μ C A B p.1 p.2) := by
  exact compact_parameter_continuous μ hC (fun p : V × V ↦ fun g ↦ B (A g p.1) (A g p.2)) (mean_pair_joint_integrand A h hc)

theorem series_mean_exists {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [T2Space G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ] {C : Set G} (hC : IsCompact C) {V :
    Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] (A : G → V →L[ℂ] V) (ha : ∀ x,
    Continuous fun g ↦ A g x) {B : Positive.Form V} (hc : Continuous fun z : V × V ↦ B z.1 z.2) (hp
    : ∀ x, Positive.Nonnegative (B x x)) :
    ∃ D : Positive.Form V, ∀ x y, D x y = meanPair μ C A B x y := by
  exact mean_pair_form (meanPair μ C A B)
    (orbit_add_right μ C A (orbit_integrand μ hC A ha hc))
    (orbit_smul_right μ C A (B := B)) (orbit_conjugate μ C A hp)

theorem series_mean_nonnegative {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [T2Space G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ] {C : Set G} (hC : IsCompact C) {V :
    Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] (A : G → V →L[ℂ] V) (ha : ∀ x,
    Continuous fun g ↦ A g x) {B : Positive.Form V} (hc : Continuous fun z : V × V ↦ B z.1 z.2) (hp
    : ∀ x, Positive.Nonnegative (B x x)) (x : V) :
    Positive.Nonnegative (meanPair μ C A B x x) := by
  have hi := orbit_integrand μ hC A ha hc x x
  refine ⟨?_, orbit_imaginary_part μ C A hp x hi⟩
  rw [orbit_real_part μ C A x hi]
  exact integral_nonneg fun g ↦ (hp _).1

theorem series_mean_strict {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [T2Space G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ] {C : Set G} (hC : IsCompact C)
    [μ.IsOpenPosMeasure] {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] (A : G → V
    →L[ℂ] V) (ha : ∀ x, Continuous fun g ↦ A g x) {B : Positive.Form V} (hc : Continuous fun z : V
    × V ↦ B z.1 z.2) (hp : ∀ x, Positive.Nonnegative (B x x)) (g : G) (hg : C ∈ 𝓝 g) (hi : ∀ x, A g
    x = x) (x : V) (hx : 0 < (B x x).re) :
    0 < (meanPair μ C A B x x).re := by
  rw [orbit_real_part μ C A x (orbit_integrand μ hC A ha hc x x)]
  exact mean_pair_positive μ hC (fun k ↦ (B (A k x) (A k x)).re)
    (Complex.continuous_re.comp (hc.comp ((ha x).prodMk (ha x))))
    (fun k ↦ (hp _).1) g hg (by rw [hi]; exact hx)

theorem series_slope_integral {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [T2Space G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ] {C : Set G} (hC : IsCompact C) {V :
    Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] (A : G → V →L[ℂ] V) (ha : ∀ x,
    Continuous fun g ↦ A g x) (B : ℕ → Positive.Form V) (hc : ∀ n, Continuous fun z : V × V ↦ B n
    z.1 z.2) (D : ℕ → Positive.Form V) (n : ℕ) (hl : ∀ x y, levelSum D n x y = meanPair μ C A
    (levelSum B n) x y) (H : Module.End ℂ V) (K : G → Module.End ℂ V) (ht : ∀ g x, A g (H x) = K g
    (A g x)) (x : V) :
    levelSlope D n H x = ∫ g in C, levelSlope B n (K g) (A g x) ∂μ := by
  have hi := orbit_integrand μ hC A ha (level_form_continuous B hc n)
  have h1 := hi (H x) x
  have h2 := hi x (H x)
  unfold levelSlope
  rw [hl (H x) x, hl x (H x)]
  unfold meanPair
  rw [← integral_add h1 h2]
  have e := (integral_re (Integrable.add h1 h2)).symm
  refine e.trans (integral_congr_ae (Eventually.of_forall fun g ↦ ?_))
  dsimp
  rw [ht]

end BMSZ.Theory.Paper.JAMS
