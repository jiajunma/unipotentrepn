import CombUnipotent.Theory.JAMSCovarianceAction
import CombUnipotent.Theory.JAMSCompactMass

/-! # Matrix entries and estimates for the trace acting on an orbit -/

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
open MeasureTheory

theorem covariant_coefficient_squares {V : Type} [AddCommGroup V] [Module ℂ V] {B : Positive.Form
    V} (hp : ∀ x, Positive.Nonnegative (B x x)) {ι : Type} [Fintype ι] (u : ι → V) (a : ι → ℂ) (M :
    ℝ) (ha : ∀ i, ‖a i‖ ≤ M) :
    (∑ i, (B (a i • u i) (a i • u i)).re) ≤ M^2 * (∑ i, (B (u i) (u i)).re) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ covariant_square_bound hp (u i) (a i) (ha i) (covariant_diagonal_scalar hp _ _)

theorem covariant_level_gain {V : Type} [AddCommGroup V] [Module ℂ V] {B : Positive.Form V} (hp : ∀
    x, Positive.Nonnegative (B x x)) (p q n : ℕ) (D : Module.End ℂ V) (hw : ∀ x y, B x (D y) =
    (ladderWeight p q n : ℂ) * B x y) (x : V) {Z : ℝ} (hz : (B (D x) (D x)).re ≤ Z) :
    ((n:ℝ)+1) * (B x x).re ≤ 2*(B x x).re + Z := by
  exact (covariant_level_estimate hp p q n D hw (covariant_level_lower _ _ _) x).trans (add_le_add le_rfl hz)

theorem covariant_orbit_integrable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [T2Space G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ] {C : Set G} (hC :
    IsCompact C) {X : Action G} (ho : ∀ v, Continuous fun g ↦ X.act g v) {B : Positive.Form X.V}
    (hc : Continuous fun z : X.V × X.V ↦ B z.1 z.2) (x : X.V) :
    IntegrableOn (fun g ↦ (B (X.act g x) (X.act g x)).re) C μ := by
  have hh : Continuous (fun g ↦ (B (X.act g x) (X.act g x)).re) :=
    Complex.continuous_re.comp (hc.comp ((ho x).prodMk (ho x)))
  exact hh.continuousOn.integrableOn_compact hC

theorem covariant_orbit_nonneg {G : Type} [Group G] [MeasurableSpace G] (X : Action G) (μ : Measure
    G) (C : Set G) {B : Positive.Form X.V} (hp : ∀ v, Positive.Nonnegative (B v v)) (x : X.V) :
    0 ≤ orbitIntegral X μ C B x := by
  unfold orbitIntegral
  exact integral_nonneg fun g ↦ (hp _).1

theorem covariant_set_gain {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [T2Space G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ] {C : Set G} (hC :
    IsCompact C) (f b : G → ℝ) (hf : IntegrableOn f C μ) (hb : IntegrableOn b C μ) (s K : ℝ) (h : ∀
    g ∈ C, s*f g ≤ 2*f g + K*b g) :
    s*(∫ g in C, f g ∂μ) ≤ (∫ g in C, 2*f g + K*b g ∂μ) := by
  have hu : Integrable f (μ.restrict C) := hf
  have hv : Integrable b (μ.restrict C) := hb
  rw [← integral_const_mul]
  exact setIntegral_mono_on (hu.const_mul s) ((hu.const_mul 2).add (hv.const_mul K)) hC.measurableSet h

theorem covariant_set_linear {G : Type} [MeasurableSpace G] (μ : Measure G) (C : Set G) (f b : G →
    ℝ) (hf : IntegrableOn f C μ) (hb : IntegrableOn b C μ) (K : ℝ) :
    (∫ g in C, 2*f g+K*b g ∂μ) = 2*(∫ g in C, f g ∂μ) + K*(∫ g in C, b g ∂μ) := by
  have hu : Integrable (fun g ↦ 2*f g) (μ.restrict C) := (show Integrable f (μ.restrict C) from hf).const_mul 2
  have hv : Integrable (fun g ↦ K*b g) (μ.restrict C) := (show Integrable b (μ.restrict C) from hb).const_mul K
  rw [integral_add hu hv, integral_const_mul, integral_const_mul]

theorem covariant_set_sum {G : Type} [MeasurableSpace G] (μ : Measure G) (C : Set G) {ι : Type}
    [Fintype ι] (b : ι → G → ℝ) (hb : ∀ i, IntegrableOn (b i) C μ) :
    (∫ g in C, (∑ i, b i g) ∂μ) = ∑ i, (∫ g in C, b i g ∂μ) := by
  simpa using (integral_finsetSum (μ := μ.restrict C) (f := b) Finset.univ (fun i _ ↦ hb i))

theorem covariant_set_summable {G : Type} [MeasurableSpace G] (μ : Measure G) (C : Set G) {ι :
    Type} [Fintype ι] (b : ι → G → ℝ) (hb : ∀ i, IntegrableOn (b i) C μ) :
    IntegrableOn (fun g ↦ (∑ i, b i g)) C μ := by
  unfold IntegrableOn at hb ⊢
  simpa using (integrable_finsetSum (μ := μ.restrict C) (f := b) Finset.univ (fun i _ ↦ hb i))

theorem covariant_sum_bound {V : Type} [AddCommGroup V] [Module ℂ V] {B : Positive.Form V} (hp : ∀
    x, Positive.Nonnegative (B x x)) {ι : Type} [Fintype ι] (u : ι → V) :
    (B (∑ i, u i) (∑ i, u i)).re ≤ (Fintype.card ι:ℝ) * (∑ i, (B (u i) (u i)).re) := by
  rw [covariant_sum_expansion]
  exact covariant_real_sum_bound (fun i j ↦ (B (u i) (u j)).re) (fun i ↦ (B (u i) (u i)).re) (fun i j ↦ covariant_cross_le hp _ _)

theorem unitary_entry_covariance {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (hc : TypeACW unitaryMatrix X d) (hd :
    Differentiates unitaryMatrix X d) (g : Unitary cv z) (i j : Fin (z.1+z.2)) (x : X.V) :
    (X.act g (d (generator i j) x) = ∑ a, ∑ b, (unitaryMatrix g a i * unitaryMatrix g⁻¹ j b) • d
      (generator a b) (X.act g x)) ∧ (d (generator i j) (X.act g x) = ∑ a, ∑ b, (unitaryMatrix
      g⁻¹ a i * unitaryMatrix g j b) • X.act g (d (generator a b) x)) := by
  exact ⟨unitary_forward_entries (X := X) (d := d) (unitary_matrix_covariance hc hd) g i j x,
    unitary_backward_entries (X := X) (d := d) (unitary_matrix_covariance hc hd) g i j x⟩

theorem unitary_trace_conjugation {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (hc : TypeACW unitaryMatrix X d) (hd :
    Differentiates unitaryMatrix X d) {p : ℕ} (a : Fin p → Fin (z.1+z.2)) (g : Unitary cv z) (x :
    X.V) :
    blockSum (fun i j ↦ d (generator i j)) a (X.act g x) = ∑ u : Fin p × Fin (z.1+z.2) × Fin
      (z.1+z.2), (unitaryMatrix g⁻¹ u.2.1 (a u.1) * unitaryMatrix g (a u.1) u.2.2) • X.act g (d
      (generator u.2.1 u.2.2) x) := by
  exact unitary_trace_expansion (X := X) (d := d)
    (unitary_backward_entries (X := X) (d := d) (unitary_matrix_covariance hc hd)) a g x

end BMSZ.Theory.Paper.JAMS
