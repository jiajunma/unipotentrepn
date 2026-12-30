import CombUnipotent.Theory.JAMSSeriesEstimates
import CombUnipotent.Theory.JAMSSeriesCancellation
import CombUnipotent.Theory.JAMSMassOperators

/-! # Cancellation and bounds for the last two levels -/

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

theorem series_conjugate_transport {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (ht : TypeACW unitaryMatrix X d) (hd :
    Differentiates unitaryMatrix X d) (A : Signature.Sq (cv,z)) (hs : formSkew (cv,z) A) (g :
    Unitary cv z) (x : X.V) :
    operators X g (signedAction X d A x) = signedAction X d (Signature.projection (cv,z) g * A *
      Signature.projection (cv,z) g⁻¹) (operators X g x) := by
  haveI : PolynormableSpace ℂ X.V := ht.1
  haveI : SeparatingDual ℂ X.V := SectionTen.Moment.separating
  exact covariant_skew hd g A hs x

theorem series_cross_bound {V : Type} [AddCommGroup V] [Module ℂ V] (B : ℕ → Positive.Form V) (hp :
    ∀ n x, Positive.Nonnegative (B n x x)) (R F : Module.End ℂ V) (h0 : ∀ x y, B 0 x (R y) = 0) (hl
    : ∀ k x y, B (k+1) (R x) y = -B k x (F y)) (hr : ∀ k x y, B (k+1) x (R y) = -B k (F x) y) (n :
    ℕ) {M : ℝ} (hM : 0 ≤ M) (c : ℂ) (hc : ‖c‖ ≤ M) (x : V) :
    |levelSlope B n (c • R + conj c • F) x| ≤ 2*M*((B n x x).re + (B n (F x) (F x)).re) := by
  have h1 := level_cross_left_sum B R F (level_zero_left B hp R h0) hl n
  have h2 := level_cross_right_sum B R F h0 hr n
  rw [level_cross_endpoint B n R F h1 h2 c x]
  exact series_pair_boundary (hp n) hM c hc x (F x)

theorem series_cross_collect {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (B : ℕ →
    Positive.Form V) (n : ℕ) (F : Fin p → Fin q → Module.End ℂ V) (T : Fin p → Fin q → Module.End ℂ
    V) {M : ℝ} (hM : 0 ≤ M) (x : V) (hz : ∀ i j, |levelSlope B n (T i j) x| ≤ 2*M*((B n x x).re +
    (B n (F i j x) (F i j x)).re)) :
    |levelSlope B n (∑ i, ∑ j, T i j) x| ≤ 2*M*((p:ℝ)*(q:ℝ)*(B n x x).re + ∑ i, ∑ j, (B n (F i j
      x) (F i j x)).re) := by
  simp only [level_slope_sum]
  exact series_pair_collect hM _ (fun i j ↦ (B n (F i j x) (F i j x)).re)
    (fun i j ↦ levelSlope B n (T i j) x) hz

theorem series_line_adjoint_left {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] {p q
    r : ℕ} (E : Fin r → Fin r → Module.End ℂ V) (a : Fin p → Fin r) (b : Fin q → Fin r) (B : ℕ →
    Positive.Form V) (hl : ∀ k, LadderLevel E a b k (B k)) (n : ℕ) :
    BlockAdjoints E a (levelSum B n) ∧ BlockAdjoints E b (levelSum B n) := by
  exact ⟨level_adjoints B E a (fun k ↦ (hl k).2.2.2.1) n,
    level_adjoints B E b (fun k ↦ (hl k).2.2.2.2) n⟩

theorem series_orbit_bound {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [T2Space G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ] {C : Set G} (hC :
    IsCompact C) {X : Action G} (ho : ∀ x, Continuous fun g ↦ X.act g x) (B : ℕ → Positive.Form
    X.V) (hb : ∀ n, Continuous fun z : X.V × X.V ↦ B n z.1 z.2) (K : G → Module.End ℂ X.V) (n : ℕ)
    (x : X.V) (d : ℝ) (h : ∀ g ∈ C, |levelSlope B n (K g) (X.act g x)| ≤ d * (((n:ℝ)+1)^2 * ((B n
    (X.act g x) (X.act g x)).re+(B (n+1) (X.act g x) (X.act g x)).re))) :
    |(∫ g in C, levelSlope B n (K g) (X.act g x) ∂μ)| ≤ d * (((n:ℝ)+1)^2 * (orbitIntegral X μ C
      (B n) x+orbitIntegral X μ C (B (n+1)) x)) := by
  let b := fun (k : ℕ) g ↦ (B k (X.act g x) (X.act g x)).re
  have hi (k : ℕ) : IntegrableOn (b k) C μ :=
    (covariant_orbit_integrands μ hC ho (hb k) (fun _ : Unit ↦ id) x).1
  rw [← mul_assoc]
  refine series_integral_estimate μ C hC.measurableSet (fun g ↦ levelSlope B n (K g) (X.act g x)) (b n) (b (n+1)) _ (hi n) (hi (n+1)) ?_
  intro g hg
  rw [mul_assoc]
  exact h g hg

theorem series_successor_estimate {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (F : Fin p →
    Fin q → Module.End ℂ V) (B : Positive.Form V) (hp : ∀ k x, Positive.Nonnegative (ladderForm F B
    k x x)) (n : ℕ) {M : ℝ} (hM : 0 ≤ M) (x : V) :
    2*M*((p:ℝ)*(q:ℝ)*(ladderForm F B n x x).re + (∑ i, ∑ j, (ladderForm F B n (F i j x) (F i j
      x)).re)) ≤ (2*M*((p:ℝ)*(q:ℝ)+(((max p q : ℕ):ℝ)+1)^2)) * (((n:ℝ)+1)^2 * ((ladderForm F B n
      x x).re + (ladderForm F B (n+1) x x).re)) := by
  rw [mass_successor_diagonal F B n x]
  exact series_factor_combine p q n hM _ _ (hp n x).1 (hp (n+1) x).1 (series_factor_upper p q n)

end BMSZ.Theory.Paper.JAMS
