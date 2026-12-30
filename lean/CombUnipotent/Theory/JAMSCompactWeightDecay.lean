import CombUnipotent.Theory.JAMSCompactInduction
import CombUnipotent.Theory.JAMSCompactMajorants

/-! # Rapid decay on compact vector sets for both ordered blocks -/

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

theorem compact_boundary_decay {V : Type} [TopologicalSpace V] {I : ℕ → V → ℝ} (h :
    CompactRapidDecay I) (hp : ∀ n x, 0 ≤ I n x) {ι : Type} [Fintype ι] (Y : ι → V → V) (hY : ∀ i,
    Continuous (Y i)) (m : ℕ) {c : ℝ} (hc : 0 ≤ c) (S : Set V) (hS : IsCompact S) :
    ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds 0) ∧ ∀ (n : ℕ) (x : V), x ∈ S → c *
      (((n:ℝ)+1)^m * ∑ i, (I n (Y i x)+I (n+1) (Y i x))) ≤ f n := by
  have h1 := compact_rapid_pair h hp
  have h2 := compact_rapid_weighted_entries h1 Y hY m hc
  obtain ⟨f, hf, hu⟩ := compact_rapid_vanishing h2 0 S hS
  refine ⟨f, hf, ?_⟩
  intro n x hx
  simpa only [pow_zero, one_mul] using hu n x hx

theorem compact_pair_majorant {V : Type} [TopologicalSpace V] {I : ℕ → V → ℝ} (h :
    CompactRapidDecay I) (S : Set (V × V)) (hS : IsCompact S) :
    ∃ f : ℕ → ℝ, Summable f ∧ ∀ (n : ℕ) (x : V × V), x ∈ S → I n x.1 + I n x.2 ≤ f n := by
  exact compact_rapid_majorant (compact_rapid_two_vectors h) S hS

theorem compact_polynomial_of_mass {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [T2Space G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ] {C : Set G} (hC :
    IsCompact C) {X : Action G} (ho : ∀ v, Continuous fun g ↦ X.act g v) (B : ℕ → Positive.Form
    X.V) (hb : ∀ n, Continuous fun z : X.V × X.V ↦ B n z.1 z.2) (hp : ∀ n x, Positive.Nonnegative
    (B n x x)) {w : G → ℝ} (hw : Continuous w) (hwpos : ∀ g, 0 < w g) (hi : ∀ n x, Integrable (fun
    g ↦ w g ^ 2 * (B n (X.act g x) (X.act g x)).re) μ) (D : ℕ) (A : X.V → ℝ) (hA : Continuous A) (h
    : ∀ (n : ℕ) (x : X.V), (∫ g, w g ^ 2 * (B n (X.act g x) (X.act g x)).re ∂μ) ≤ ((n:ℝ)+1)^D * A
    x) :
    CompactPowerBound (fun n ↦ orbitIntegral X μ C (B n)) D 0 := by
  have ht := compact_weight_transfer μ hC ho B hb hp hw hwpos hi
  exact compact_growth_majorized (I := fun n x ↦ ∫ g, w g ^ 2 * (B n (X.act g x) (X.act g x)).re ∂μ) D A hA h ht

theorem compact_weight_decay {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (hc : TypeACW unitaryMatrix X d) (hd :
    Differentiates unitaryMatrix X d) [MeasurableSpace (Unitary cv z)] [BorelSpace (Unitary cv z)]
    (μ : Measure (Unitary cv z)) [IsFiniteMeasureOnCompacts μ] (C : Set (Unitary cv z)) (hC :
    IsCompact C) {p : ℕ} (a : Fin p → Fin (z.1+z.2)) {q : ℕ} (b : Fin q → Fin (z.1+z.2)) (he : ∀ i
    j, Continuous (d (generator i j))) {B : Positive.Form X.V} (hl : ∀ n, LadderLevel (fun i j ↦ d
    (generator i j)) a b n (ladderForm (fun i j ↦ d (generator (b j) (a i))) B n)) (D : ℕ) (hi :
    CompactPowerBound (fun n ↦ orbitIntegral X μ C (ladderForm (fun i j ↦ d (generator (b j) (a
    i))) B n)) D 0) :
    CompactRapidDecay (fun n ↦ orbitIntegral X μ C (ladderForm (fun i j ↦ d (generator (b j) (a
      i))) B n)) := by
  let F := fun n ↦ (ladderForm (fun i j ↦ d (generator (b j) (a i))) B n)
  obtain ⟨hb, hp, hw⟩ := covariant_weight_data (X := X) (d := d) a b F hl
  apply covariant_orbit_rapid (X := X) (d := d) μ C p he F D hi
  obtain ⟨M, hM, ha⟩ := unitary_compact_constants a C hC
  refine ⟨_, hM, ?_⟩
  intro n x
  apply compact_integral_gain (X := X) μ hC hc.2.2.2.1 (hb n)
    (fun u : Fin p × Fin (z.1 + z.2) × Fin (z.1 + z.2) ↦ fun x : X.V ↦ d (generator u.2.1 u.2.2) x) x
  intro g hg
  exact unitary_compact_pointwise hc hd a q n (hp n) (hw n) g x (ha g hg)

end BMSZ.Theory.Paper.JAMS
