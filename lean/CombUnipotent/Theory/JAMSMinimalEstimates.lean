import CombUnipotent.Theory.JAMSMassInitialOrder
import CombUnipotent.Theory.JAMSCompactWeightDecay
import CombUnipotent.Theory.JAMSMinimalDirections

/-! # A continuous bound on the masses and its restriction to compact sets -/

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

theorem minimal_continuous_bound {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} [MeasurableSpace (Unitary cv z)]
    [BorelSpace (Unitary cv z)] (μ : Measure (Unitary cv z)) [μ.IsHaarMeasure] {p q : ℕ} {a : Fin p
    → Fin (z.1+z.2)} {b : Fin q → Fin (z.1+z.2)} (B : Positive.Form X.V) (w : Unitary cv z → ℝ) (hi
    : ∃ A : X.V → ℝ, Continuous A ∧ ∀ v : X.V, MassFinite μ w B (fun g ↦ X.act g v) ∧ massTotal μ w
    B (fun g ↦ X.act g v) ≤ A v) (hu : ∃ D : ℕ, ∀ v : X.V, MassFinite μ w B (fun g ↦ X.act g v) → ∀
    n, MassFinite μ w ((ladderForm (fun i j ↦ d (generator (b j) (a i))) B) n) (fun g ↦ X.act g v)
    ∧ massTotal μ w ((ladderForm (fun i j ↦ d (generator (b j) (a i))) B) n) (fun g ↦ X.act g v) ≤
    ((n:ℝ)+1)^D * massTotal μ w B (fun g ↦ X.act g v)) :
    ∃ A : X.V → ℝ, Continuous A ∧ ∃ D : ℕ, ∀ (n : ℕ) (v : X.V), MassFinite μ w ((ladderForm (fun
      i j ↦ d (generator (b j) (a i))) B) n) (fun g ↦ X.act g v) ∧ massTotal μ w ((ladderForm
      (fun i j ↦ d (generator (b j) (a i))) B) n) (fun g ↦ X.act g v) ≤ ((n:ℝ)+1)^D * A v := by
  letI : SecondCountableTopology (Unitary cv z) :=
    signed_group_second_countable (cv, z)
  obtain ⟨A, hA, ha0⟩ := hi
  exact ⟨A, hA,
    mass_uniform_majorant (X := X) (E := fun i j ↦ d (generator i j))
      (a := a) (b := b) (B := B) μ w A ha0 hu⟩

theorem minimal_initial_weight {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (ht : TypeACW unitaryMatrix X d)
    [MeasurableSpace (Unitary cv z)] [BorelSpace (Unitary cv z)] (μ : Measure (Unitary cv z))
    [μ.IsHaarMeasure] {p q : ℕ} {a : Fin p → Fin (z.1+z.2)} {b : Fin q → Fin (z.1+z.2)} (B :
    Positive.Form X.V) (hc : Continuous (fun z : X.V × X.V ↦ B z.1 z.2)) (hp : (∀ x,
    Positive.Nonnegative (B x x))) (hw : ∀ k : ℕ, ∃ w : Unitary cv z → ℝ, Continuous w ∧ (∀ x, 0 <
    w x) ∧ (∀ r : ℝ, 0 < r → IsCompact {x | r ≤ w x}) ∧ Integrable (fun x ↦ w x ^ 2 *
    BMSZ.Theory.Paper.JAMS.height unitaryMatrix x ^ (2*k)) μ ∧ ∃ C : ℝ, 0 ≤ C ∧ (∀ i j, MassLine X
    w C (d (generator (a i) (b j)) + d (generator (b j) (a i)))) ∧ (∀ i j, MassLine X w C
    (Complex.I • (d (generator (a i) (b j)) - d (generator (b j) (a i)))))) :
    ∃ w : Unitary cv z → ℝ, Continuous w ∧ (∀ x, 0 < w x) ∧ (∀ r : ℝ, 0 < r → IsCompact {x | r ≤
      w x}) ∧ ∃ C : ℝ, 0 ≤ C ∧ (∀ i j, MassLine X w C (d (generator (a i) (b j)) + d (generator
      (b j) (a i)))) ∧ (∀ i j, MassLine X w C (Complex.I • (d (generator (a i) (b j)) - d
      (generator (b j) (a i))))) ∧ ∃ A : X.V → ℝ, Continuous A ∧ ∀ v : X.V, MassFinite μ w B
      (fun g ↦ X.act g v) ∧ massTotal μ w B (fun g ↦ X.act g v) ≤ A v := by
  haveI : SecondCountableTopology (Unitary cv z) := signed_group_second_countable (cv, z)
  obtain ⟨k, hk⟩ := mass_initial_order μ ht hc hp
  obtain ⟨w, hwc, hwp, hs, hi, C, hC, hP, hQ⟩ := hw k
  exact ⟨w, hwc, hwp, hs, C, hC, hP, hQ, hk w hwc hi⟩

theorem minimal_mass_exponent {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (ht : TypeACW unitaryMatrix X d)
    [MeasurableSpace (Unitary cv z)] [BorelSpace (Unitary cv z)] (μ : Measure (Unitary cv z))
    [μ.IsHaarMeasure] {p q : ℕ} {a : Fin p → Fin (z.1+z.2)} {b : Fin q → Fin (z.1+z.2)} (hab : ∀ i
    j, a i ≠ b j) (hm : Minors (unshift (fun i j ↦ d (generator i j)))) (hz : blockSum (fun i j ↦ d
    (generator i j)) b = -blockSum (fun i j ↦ d (generator i j)) a) (he : ∀ i j, Continuous (d
    (generator i j))) (B : Positive.Form X.V) (hl : ∀ n, LadderLevel (fun i j ↦ d (generator i j))
    a b n ((ladderForm (fun i j ↦ d (generator (b j) (a i))) B) n)) (w : Unitary cv z → ℝ) (hcw :
    Continuous w) (hpos : ∀ g, 0 < w g) (hk : ∀ r : ℝ, 0 < r → IsCompact {g | r ≤ w g}) (C : ℝ) (hC
    : 0 ≤ C) (hP : ∀ i j, MassLine X w C (d (generator (a i) (b j)) + d (generator (b j) (a i))))
    (hQ : ∀ i j, MassLine X w C (Complex.I • (d (generator (a i) (b j)) - d (generator (b j) (a
    i))))) :
    ∃ D : ℕ, ∀ v : X.V, MassFinite μ w B (fun g ↦ X.act g v) → ∀ n, MassFinite μ w ((ladderForm
      (fun i j ↦ d (generator (b j) (a i))) B) n) (fun g ↦ X.act g v) ∧ massTotal μ w
      ((ladderForm (fun i j ↦ d (generator (b j) (a i))) B) n) (fun g ↦ X.act g v) ≤ ((n:ℝ)+1)^D
      * massTotal μ w B (fun g ↦ X.act g v) := by
  letI : SecondCountableTopology (Unitary cv z) := signed_group_second_countable (cv, z)
  exact block_integral_bound (X := X) (E := (fun i j ↦ d (generator i j))) (a := a) (b := b) (B := B) μ hcw hpos hk hC ht.2.2.2.1 hm hab hz he hP hQ hl

theorem minimal_rapid_on_compacts {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (ht : TypeACW unitaryMatrix X d) (hd :
    Differentiates unitaryMatrix X d) [MeasurableSpace (Unitary cv z)] [BorelSpace (Unitary cv z)]
    (μ : Measure (Unitary cv z)) [μ.IsHaarMeasure] {p q : ℕ} {a : Fin p → Fin (z.1+z.2)} {b : Fin q
    → Fin (z.1+z.2)} (he : ∀ i j, Continuous (d (generator i j))) (B : Positive.Form X.V) (hl : ∀
    n, LadderLevel (fun i j ↦ d (generator i j)) a b n ((ladderForm (fun i j ↦ d (generator (b j)
    (a i))) B) n)) (hu : ∃ D : ℕ, ∀ C, IsCompact C → CompactPowerBound (fun n ↦ orbitIntegral X μ C
    ((ladderForm (fun i j ↦ d (generator (b j) (a i))) B) n)) D 0) :
    ∀ C, IsCompact C → CompactRapidDecay (fun n ↦ orbitIntegral X μ C ((ladderForm (fun i j ↦ d
      (generator (b j) (a i))) B) n)) := by
  obtain ⟨D, hD⟩ := hu
  intro C hC
  exact compact_weight_decay ht hd μ C hC a b he hl D (hD C hC)

theorem minimal_unweight_compacts {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (ht : TypeACW unitaryMatrix X d)
    [MeasurableSpace (Unitary cv z)] [BorelSpace (Unitary cv z)] (μ : Measure (Unitary cv z))
    [μ.IsHaarMeasure] {p q : ℕ} {a : Fin p → Fin (z.1+z.2)} {b : Fin q → Fin (z.1+z.2)} (B :
    Positive.Form X.V) (hl : ∀ n, LadderLevel (fun i j ↦ d (generator i j)) a b n ((ladderForm (fun
    i j ↦ d (generator (b j) (a i))) B) n)) (w : Unitary cv z → ℝ) (hcw : Continuous w) (hpos : ∀
    g, 0 < w g) (A : X.V → ℝ) (hA : Continuous A) (hu : ∃ D : ℕ, ∀ (n : ℕ) (v : X.V), MassFinite μ
    w ((ladderForm (fun i j ↦ d (generator (b j) (a i))) B) n) (fun g ↦ X.act g v) ∧ massTotal μ w
    ((ladderForm (fun i j ↦ d (generator (b j) (a i))) B) n) (fun g ↦ X.act g v) ≤ ((n:ℝ)+1)^D * A
    v) :
    ∃ D : ℕ, ∀ C, IsCompact C → CompactPowerBound (fun n ↦ orbitIntegral X μ C ((ladderForm (fun
      i j ↦ d (generator (b j) (a i))) B) n)) D 0 := by
  obtain ⟨D, hD⟩ := hu
  refine ⟨D, ?_⟩
  intro C hC
  exact compact_polynomial_of_mass (X := X) μ hC ht.2.2.2.1
    (ladderForm (fun i j ↦ d (generator (b j) (a i))) B)
    (fun n ↦ (hl n).1) (fun n ↦ (hl n).2.1) hcw hpos
    (fun n x ↦ (hD n x).1) D A hA (fun n x ↦ (hD n x).2)

end BMSZ.Theory.Paper.JAMS
