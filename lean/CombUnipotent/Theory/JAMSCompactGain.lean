import CombUnipotent.Theory.JAMSCovarianceBounds
import CombUnipotent.Theory.JAMSCompactPowers

/-! # Conjugated trace and gain of one power -/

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

theorem compact_power_induction {V : Type} [TopologicalSpace V] {I : ℕ → V → ℝ} {d : ℕ} (h :
    CompactPowerBound I d 0) (hs : ∀ m, CompactPowerBound I d m → CompactPowerBound I d (m+1)) :
    CompactRapidDecay I := by
  exact compact_power_cancel (compact_power_all h hs)

theorem compact_power_step {V : Type} [TopologicalSpace V] {I : ℕ → V → ℝ} {d m : ℕ} {ι : Type}
    [Fintype ι] (Y : ι → V → V) (hY : ∀ i, Continuous (Y i)) {K : ℝ} (hK : 0 ≤ K) (hrec : ∀ (n : ℕ)
    (x : V), ((n:ℝ)+1) * I n x ≤ 2 * I n x + K * ∑ i, I n (Y i x)) (H : CompactPowerBound I d m) :
    CompactPowerBound I d (m+1) := by
  intro S hS
  obtain ⟨T, hT, hs, hy⟩ := covariant_compact_images Y hY S hS
  obtain ⟨A, ha, ht⟩ := H T hT
  refine ⟨(2 + K * (Fintype.card ι : ℝ)) * A, by positivity, ?_⟩
  intro n x hx
  rw [mul_assoc]
  refine (compact_power_distribute (I n x) (fun i ↦ I n (Y i x)) n m K (hrec n x)).trans ?_
  exact compact_power_aggregate _ (fun i ↦ ((n : ℝ) + 1) ^ m * I n (Y i x)) hK
    (ht n x (hs hx)) (fun i ↦ ht n _ (hy i x hx))

theorem covariant_linear_combination {V : Type} [AddCommGroup V] [Module ℂ V] {B : Positive.Form V}
    (hp : ∀ x, Positive.Nonnegative (B x x)) {ι : Type} [Fintype ι] (u : ι → V) (a : ι → ℂ) (M : ℝ)
    (ha : ∀ i, ‖a i‖ ≤ M) :
    (B (∑ i, a i • u i) (∑ i, a i • u i)).re ≤ (Fintype.card ι:ℝ) * M^2 * (∑ i, (B (u i) (u
      i)).re) := by
  refine (covariant_sum_bound hp (fun i ↦ a i • u i)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (covariant_coefficient_squares hp u a M ha) (by positivity)

theorem covariant_orbit_integrands {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [T2Space G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ] {C : Set G} (hC :
    IsCompact C) {X : Action G} (ho : ∀ v, Continuous fun g ↦ X.act g v) {B : Positive.Form X.V}
    (hc : Continuous fun z : X.V × X.V ↦ B z.1 z.2) {ι : Type} [Fintype ι] (Y : ι → X.V → X.V) (x :
    X.V) :
    IntegrableOn (fun g ↦ (B (X.act g x) (X.act g x)).re) C μ ∧ ∀ i, IntegrableOn (fun g ↦ (B
      (X.act g (Y i x)) (X.act g (Y i x))).re) C μ := by
  exact ⟨covariant_orbit_integrable μ hC ho hc x, fun i ↦ covariant_orbit_integrable μ hC ho hc (Y i x)⟩

theorem covariant_rapid_nonnegative {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [T2Space G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (C : Set G) (X :
    Action G) (B : ℕ → Positive.Form X.V) (hp : ∀ n x, Positive.Nonnegative (B n x x)) :
    ∀ n x, 0 ≤ orbitIntegral X μ C (B n) x := by
  exact fun n x ↦ covariant_orbit_nonneg X μ C (hp n) x

theorem covariant_set_family {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [T2Space G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ] {C : Set G} (hC :
    IsCompact C) {ι : Type} [Fintype ι] (f : G → ℝ) (b : ι → G → ℝ) (hf : IntegrableOn f C μ) (hb :
    ∀ i, IntegrableOn (b i) C μ) (s K : ℝ) (h : ∀ g ∈ C, s * f g ≤ 2*f g + K*(∑ i, b i g)) :
    s*(∫ g in C, f g ∂μ) ≤ 2*(∫ g in C, f g ∂μ) + K*(∑ i, (∫ g in C, b i g ∂μ)) := by
  have hi := covariant_set_summable μ C b hb
  have he := covariant_set_gain μ hC f (fun g ↦ ∑ i, b i g) hf hi s K h
  rw [covariant_set_linear μ C f (fun g ↦ ∑ i, b i g) hf hi K, covariant_set_sum μ C b hb] at he
  exact he

theorem covariant_trace_square {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (hc : TypeACW unitaryMatrix X d) (hd :
    Differentiates unitaryMatrix X d) {p : ℕ} (a : Fin p → Fin (z.1+z.2)) {B : Positive.Form X.V}
    (hp : ∀ x, Positive.Nonnegative (B x x)) (g : Unitary cv z) (x : X.V) {M : ℝ} (ha : ∀ (u : Fin
    p × Fin (z.1+z.2) × Fin (z.1+z.2)) , ‖unitaryMatrix g⁻¹ u.2.1 (a u.1) * unitaryMatrix g (a u.1)
    u.2.2‖ ≤ M) (hs : ∀ (u : (Fin p × Fin (z.1+z.2) × Fin (z.1+z.2)) → X.V) (a : (Fin p × Fin
    (z.1+z.2) × Fin (z.1+z.2)) → ℂ), (∀ i, ‖a i‖ ≤ M) → (B (∑ i, a i • u i) (∑ i, a i • u i)).re ≤
    (Fintype.card (Fin p × Fin (z.1+z.2) × Fin (z.1+z.2)):ℝ) * M^2 * (∑ i, (B (u i) (u i)).re)) :
    (B (blockSum (fun i j ↦ d (generator i j)) a (X.act g x)) (blockSum (fun i j ↦ d (generator
      i j)) a (X.act g x))).re ≤ ((Fintype.card (Fin p × Fin (z.1+z.2) × Fin (z.1+z.2)):ℝ) *
      M^2) * (∑ u : Fin p × Fin (z.1+z.2) × Fin (z.1+z.2), (B (X.act g (d (generator u.2.1
      u.2.2) x)) (X.act g (d (generator u.2.1 u.2.2) x))).re) := by
  rw [unitary_trace_conjugation hc hd a g x]
  exact hs (fun u ↦ X.act g (d (generator u.2.1 u.2.2) x)) (fun u : Fin p × Fin (z.1+z.2) × Fin (z.1+z.2) ↦ unitaryMatrix g⁻¹ u.2.1 (a u.1) * unitaryMatrix g (a u.1) u.2.2) ha

theorem covariant_trace_weight_gain {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} {p : ℕ} (a : Fin p → Fin (z.1+z.2)) (q n :
    ℕ) {B : Positive.Form X.V} (hp : ∀ x, Positive.Nonnegative (B x x)) (hw : ∀ x y, B x (blockSum
    (fun i j ↦ d (generator i j)) a y) = (ladderWeight p q n : ℂ) * B x y) (g : Unitary cv z) (x :
    X.V) (K : ℝ) (h : (B (blockSum (fun i j ↦ d (generator i j)) a (X.act g x)) (blockSum (fun i j
    ↦ d (generator i j)) a (X.act g x))).re ≤ K * (∑ u : Fin p × Fin (z.1+z.2) × Fin (z.1+z.2), (B
    (X.act g (d (generator u.2.1 u.2.2) x)) (X.act g (d (generator u.2.1 u.2.2) x))).re)) :
    ((n:ℝ)+1) * (B (X.act g x) (X.act g x)).re ≤ 2*(B (X.act g x) (X.act g x)).re + K * (∑ u :
      Fin p × Fin (z.1+z.2) × Fin (z.1+z.2), (B (X.act g (d (generator u.2.1 u.2.2) x)) (X.act g
      (d (generator u.2.1 u.2.2) x))).re) := by
  exact covariant_level_gain hp p q n _ hw (X.act g x) h

theorem covariant_weight_data {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} {p q : ℕ} (a : Fin p → Fin (z.1+z.2)) (b :
    Fin q → Fin (z.1+z.2)) (B : ℕ → Positive.Form X.V) (h : ∀ n, LadderLevel (fun i j ↦ d
    (generator i j)) a b n (B n)) :
    (∀ n, Continuous fun z : X.V × X.V ↦ B n z.1 z.2) ∧ (∀ n x, Positive.Nonnegative (B n x x))
      ∧ (∀ n x y, B n x (blockSum (fun i j ↦ d (generator i j)) a y) = (ladderWeight p q n : ℂ)
      * B n x y) := by exact ⟨fun n ↦ (h n).1, fun n ↦ (h n).2.1, fun n ↦ (h n).2.2.1⟩

theorem unitary_entry_family_continuous {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (he : ∀ i j, Continuous (d (generator i
    j))) (p : ℕ) (u : Fin p × Fin (z.1+z.2) × Fin (z.1+z.2)) :
    Continuous (fun x : X.V ↦ d (generator u.2.1 u.2.2) x) := by
  exact he u.2.1 u.2.2

end BMSZ.Theory.Paper.JAMS
