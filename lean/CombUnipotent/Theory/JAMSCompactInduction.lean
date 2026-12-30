import CombUnipotent.Theory.JAMSCompactGain

/-! # The uniform induction after conjugation -/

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

theorem compact_decay_induction {V : Type} [TopologicalSpace V] {I : ℕ → V → ℝ} {d : ℕ} {ι : Type}
    [Fintype ι] (Y : ι → V → V) (hY : ∀ i, Continuous (Y i)) {K : ℝ} (hK : 0 ≤ K) (hrec : ∀ (n : ℕ)
    (x : V), ((n:ℝ)+1) * I n x ≤ 2 * I n x + K * ∑ i, I n (Y i x)) (h : CompactPowerBound I d 0) :
    CompactRapidDecay I := by
  exact compact_power_induction h (fun m H ↦ compact_power_step Y hY hK hrec H)

theorem compact_integral_gain {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [T2Space G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ] {C : Set G} (hC :
    IsCompact C) {X : Action G} (ho : ∀ v, Continuous fun g ↦ X.act g v) {B : Positive.Form X.V}
    (hc : Continuous fun z : X.V × X.V ↦ B z.1 z.2) {ι : Type} [Fintype ι] (Y : ι → X.V → X.V) (x :
    X.V) (s K : ℝ) (h : ∀ g ∈ C, s * (B (X.act g x) (X.act g x)).re ≤ 2 * (B (X.act g x) (X.act g
    x)).re + K * ∑ i, (B (X.act g (Y i x)) (X.act g (Y i x))).re) :
    s * orbitIntegral X μ C B x ≤ 2*orbitIntegral X μ C B x + K * ∑ i, orbitIntegral X μ C B (Y
      i x) := by
  obtain ⟨hf, hb⟩ := covariant_orbit_integrands μ hC ho hc Y x
  exact covariant_set_family μ hC (fun g ↦ (B (X.act g x) (X.act g x)).re)
    (fun i g ↦ (B (X.act g (Y i x)) (X.act g (Y i x))).re) hf hb s K h

theorem covariant_orbit_rapid {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} [MeasurableSpace (Unitary cv z)]
    [BorelSpace (Unitary cv z)] (μ : Measure (Unitary cv z)) [IsFiniteMeasureOnCompacts μ] (C : Set
    (Unitary cv z)) (p : ℕ) (he : ∀ i j, Continuous (d (generator i j))) (B : ℕ → Positive.Form
    X.V) (D : ℕ) (hi : CompactPowerBound (fun n ↦ orbitIntegral X μ C (B n)) D 0) (h : ∃ K : ℝ, 0 ≤
    K ∧ ∀ (n : ℕ) (x : X.V), ((n:ℝ)+1) * orbitIntegral X μ C (B n) x ≤ 2*orbitIntegral X μ C (B n)
    x + K * ∑ u : Fin p × Fin (z.1+z.2) × Fin (z.1+z.2), orbitIntegral X μ C (B n) (d (generator
    u.2.1 u.2.2) x)) :
    CompactRapidDecay (fun n ↦ orbitIntegral X μ C (B n)) := by
  obtain ⟨K, hK, hrec⟩ := h
  exact compact_power_induction hi (fun m H ↦ compact_power_step
    (fun u : Fin p × Fin (z.1 + z.2) × Fin (z.1 + z.2) ↦ fun x : X.V ↦ d (generator u.2.1 u.2.2) x)
    (unitary_entry_family_continuous (X := X) (d := d) he p) hK hrec H)

theorem unitary_compact_constants {cv : Bool} {z : Signs} {p : ℕ} (a : Fin p → Fin (z.1+z.2)) (C :
    Set (Unitary cv z)) (hC : IsCompact C) :
    ∃ M : ℝ, 0 ≤ ((Fintype.card (Fin p × Fin (z.1+z.2) × Fin (z.1+z.2)):ℝ) * M^2) ∧ ∀ g ∈ C, ∀
      (u : Fin p × Fin (z.1+z.2) × Fin (z.1+z.2)) , ‖unitaryMatrix g⁻¹ u.2.1 (a u.1) *
      unitaryMatrix g (a u.1) u.2.2‖ ≤ M := by
  obtain ⟨M, _, ha⟩ := unitary_trace_coefficients a C hC
  exact ⟨M, by positivity, ha⟩

theorem unitary_compact_pointwise {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (hc : TypeACW unitaryMatrix X d) (hd :
    Differentiates unitaryMatrix X d) {p : ℕ} (a : Fin p → Fin (z.1+z.2)) (q n : ℕ) {B :
    Positive.Form X.V} (hp : ∀ x, Positive.Nonnegative (B x x)) (hw : ∀ x y, B x (blockSum (fun i j
    ↦ d (generator i j)) a y) = (ladderWeight p q n : ℂ) * B x y) (g : Unitary cv z) (x : X.V) {M :
    ℝ} (ha : ∀ (u : Fin p × Fin (z.1+z.2) × Fin (z.1+z.2)) , ‖unitaryMatrix g⁻¹ u.2.1 (a u.1) *
    unitaryMatrix g (a u.1) u.2.2‖ ≤ M) :
    ((n:ℝ)+1) * (B (X.act g x) (X.act g x)).re ≤ 2*(B (X.act g x) (X.act g x)).re +
      ((Fintype.card (Fin p × Fin (z.1+z.2) × Fin (z.1+z.2)):ℝ) * M^2) * (∑ u : Fin p × Fin
      (z.1+z.2) × Fin (z.1+z.2), (B (X.act g (d (generator u.2.1 u.2.2) x)) (X.act g (d
      (generator u.2.1 u.2.2) x))).re) := by
  apply covariant_trace_weight_gain (X:=X) (d:=d) a q n hp hw g x
  exact covariant_trace_square hc hd a hp g x ha (fun u c h ↦ covariant_linear_combination hp u c M h)

theorem unitary_power_step {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d : Family.linear.U
    (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} [MeasurableSpace (Unitary cv z)] [BorelSpace (Unitary cv
    z)] (μ : Measure (Unitary cv z)) [IsFiniteMeasureOnCompacts μ] (C : Set (Unitary cv z)) (p : ℕ)
    (he : ∀ i j, Continuous (d (generator i j))) (B : ℕ → Positive.Form X.V) (D : ℕ) (K : ℝ) (hK :
    0 ≤ K) (h : ∀ (n : ℕ) (x : X.V), ((n:ℝ)+1) * orbitIntegral X μ C (B n) x ≤ 2*orbitIntegral X μ
    C (B n) x + K * ∑ u : Fin p × Fin (z.1+z.2) × Fin (z.1+z.2), orbitIntegral X μ C (B n) (d
    (generator u.2.1 u.2.2) x)) (m : ℕ) (H : CompactPowerBound (fun n ↦ orbitIntegral X μ C (B n))
    D m) :
    CompactPowerBound (fun n ↦ orbitIntegral X μ C (B n)) D (m+1) := by
  exact compact_power_step (fun u : Fin p × Fin (z.1+z.2) × Fin (z.1+z.2) ↦ fun x : X.V ↦ d (generator u.2.1 u.2.2) x) (unitary_entry_family_continuous (X:=X) (d:=d) he p) hK h H

end BMSZ.Theory.Paper.JAMS
