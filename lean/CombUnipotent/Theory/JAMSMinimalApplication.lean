import CombUnipotent.Theory.JAMSMinimalEstimates
import CombUnipotent.Theory.JAMSMinimalOrders
import CombUnipotent.Theory.JAMSMinimalCases

/-! # From the estimates to a criterion for the minimal packet -/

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
open BMSZ.Theory.UnitaryLift
open scoped Matrix
open BMSZ.Theory.Paper.JAMS.Highest

theorem minimal_compact_bounds {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (ht : TypeACW unitaryMatrix X d) (hd :
    Differentiates unitaryMatrix X d) [MeasurableSpace (Unitary cv z)] [BorelSpace (Unitary cv z)]
    (μ : Measure (Unitary cv z)) [μ.IsHaarMeasure] {p q : ℕ} {a : Fin p → Fin (z.1+z.2)} {b : Fin q
    → Fin (z.1+z.2)} (hab : ∀ i j, a i ≠ b j) (hm : Minors (unshift (fun i j ↦ d (generator i j))))
    (hz : blockSum (fun i j ↦ d (generator i j)) b = -blockSum (fun i j ↦ d (generator i j)) a) (he
    : ∀ i j, Continuous (d (generator i j))) (B : Positive.Form X.V) (hc : Continuous (fun z : X.V
    × X.V ↦ B z.1 z.2)) (hp : (∀ x, Positive.Nonnegative (B x x))) (hl : ∀ n, LadderLevel (fun i j
    ↦ d (generator i j)) a b n ((ladderForm (fun i j ↦ d (generator (b j) (a i))) B) n)) (hw : ∀ k
    : ℕ, ∃ w : Unitary cv z → ℝ, Continuous w ∧ (∀ x, 0 < w x) ∧ (∀ r : ℝ, 0 < r → IsCompact {x | r
    ≤ w x}) ∧ Integrable (fun x ↦ w x ^ 2 * BMSZ.Theory.Paper.JAMS.height unitaryMatrix x ^ (2*k))
    μ ∧ ∃ C : ℝ, 0 ≤ C ∧ (∀ i j, MassLine X w C (d (generator (a i) (b j)) + d (generator (b j) (a
    i)))) ∧ (∀ i j, MassLine X w C (Complex.I • (d (generator (a i) (b j)) - d (generator (b j) (a
    i)))))) :
    ∀ C, IsCompact C → CompactRapidDecay (fun n ↦ orbitIntegral X μ C ((ladderForm (fun i j ↦ d
      (generator (b j) (a i))) B) n)) := by
  obtain ⟨w, hwc, hwp, hk, C, hC, hP, hQ, hi⟩ :=
    minimal_initial_weight (a := a) (b := b) ht μ B hc hp hw
  have hE := minimal_mass_exponent (a := a) (b := b) ht μ hab hm hz he B hl w hwc hwp hk C hC hP hQ
  obtain ⟨A, hA, hu⟩ :=
    minimal_continuous_bound (X := X) (d := d) (a := a) (b := b) μ B w hi hE
  have hcomp :=
    minimal_unweight_compacts (a := a) (b := b) ht μ B hl w hwc hwp A hA hu
  exact minimal_rapid_on_compacts (a := a) (b := b) ht hd μ he B hl hcomp

theorem minimal_indefinite_parameters {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} (h :
    SpecialUnitary cv z [z.1+z.2-1,1] X) :
    0 < z.1 ∧ 0 < z.2 ∧ 2 ≤ z.1 + z.2 ∧ ¬ FiniteDimensional ℂ X.V := by
  have hi := unitary_multirow_infinite h (by simp)
  obtain ⟨hp, hq⟩ := unitary_infinite_signature h hi
  exact ⟨hp, hq, by omega, hi⟩

theorem minimal_remove_genuine (hmin : ∀ (z : Signs), 0 < z.1 → 0 < z.2 → 3 ≤ z.1+z.2 → (z.1+z.2)%2
    = 0 → ∀ X : Action (Unitary true z), SpecialUnitary true z [z.1+z.2-1,1] X →
    UnitaryLift.Unitarizable X) :
    RemainingUnitaryStatement ↔ NonminimalUnitaryStatement := by
  rw [remaining_unitary_split_minimal]
  constructor
  · intro h
    exact h.2
  · intro h
    exact ⟨hmin, h⟩

theorem minimal_unitary_of_bounds {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (ht : TypeACW unitaryMatrix X d) (hd :
    Differentiates unitaryMatrix X d) (hs : X.Simple) [MeasurableSpace (Unitary cv z)] [BorelSpace
    (Unitary cv z)] (μ : Measure (Unitary cv z)) [μ.IsHaarMeasure] {p q : ℕ} {a : Fin p → Fin
    (z.1+z.2)} {b : Fin q → Fin (z.1+z.2)} (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ i j, a i ≠ b j) (ho : SeriesBlocks cv z a b) (hr : Relations (fun i j ↦ d (generator i
    j))) (hm : Minors (unshift (fun i j ↦ d (generator i j)))) (hz : blockSum (fun i j ↦ d
    (generator i j)) b = -blockSum (fun i j ↦ d (generator i j)) a) (he : ∀ i j, Continuous (d
    (generator i j))) (B : Positive.Form X.V) (hc : Continuous (fun z : X.V × X.V ↦ B z.1 z.2)) (hp
    : (∀ x, Positive.Nonnegative (B x x))) (hx : (∃ x, 0 < (B x x).re)) (hA : BlockAdjoints (fun i
    j ↦ d (generator i j)) a B) (hB : BlockAdjoints (fun i j ↦ d (generator i j)) b B) (hw : ∀ x y,
    B x (blockSum (fun i j ↦ d (generator i j)) a y) = ((((max p q : ℕ) : ℝ) / 2 : ℝ) : ℂ) * B x y)
    (h0 : ∀ i j x y, B x (d (generator (a i) (b j)) y) = 0) (hdec : (∀ n, LadderLevel (fun i j ↦ d
    (generator i j)) a b n ((ladderForm (fun i j ↦ d (generator (b j) (a i))) B) n)) → ∀ C,
    IsCompact C → CompactRapidDecay (fun n ↦ orbitIntegral X μ C ((ladderForm (fun i j ↦ d
    (generator (b j) (a i))) B) n))) :
    UnitaryLift.Unitarizable X := by
  obtain ⟨hl, hc1, hc2⟩ := minimal_ladder_identities (X := X) (d := d) ha hb hab hr hm hz he B hc hp hA hB hw h0
  exact unitary_of_compact_decay ht hd hs μ ho B hl h0 hc1 hc2 hx (hdec hl)

end BMSZ.Theory.Paper.JAMS
