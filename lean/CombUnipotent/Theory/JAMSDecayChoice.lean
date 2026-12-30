import CombUnipotent.Theory.JAMSDecayLines
import CombUnipotent.Theory.JAMSUnitaryLines

/-! # Inverse powers on exponential lines and the actual phase -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Analysis
open BMSZ.Theory.Paper.JAMS BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant
open BMSZ.Analysis.OpenCell.Induction Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator ComplexConjugate

theorem signed_common_relative {cv : Bool} {s : Signs} {ι : Type} [Fintype ι] (h : ι → ℝ → Unitary
    cv s) (hd : ∀ i, OpenCell.Compact.Direction (h i)) (A : ι → Signature.Sq (cv,s)) (ha : ∀ i t,
    Signature.projection (cv,s) (h i t) = (Family.realUnitExp (t • A i)).val) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i x, |inverseSize (signedRegular (cv,s)) m (h i t * x)
      - inverseSize (signedRegular (cv,s)) m x| ≤ C * |t| * inverseSize (signedRegular (cv,s)) m
      x := by
  refine common_relative_weight h (inverseSize (signedRegular (cv,s)) m)
    (fun x ↦ (inverse_size_positive _ _ x).le) ?_
  intro i
  obtain ⟨C,hC,hF⟩ := signed_line_size (cv,s) (h i) (hd i) (A i) (ha i)
  exact relative_power_line (signedRegular (cv,s)) (h i) C hC
    (inverse_line_estimate (signedRegular (cv,s)) (h i)
      (direction_inverse_time (h i) (hd i)) C hC hF) m

theorem signed_family_lift {cv : Bool} {s : Signs} {ι : Type} [Fintype ι] (A : ι → Signature.Sq
    (cv,s)) (hs : ∀ i, Family.formSkew (cv,s) (A i)) :
    ∃ h : ι → ℝ → Unitary cv s, (∀ i, OpenCell.Compact.Direction (h i)) ∧ (∀ i t,
      Signature.projection (cv,s) (h i t) = (Family.realUnitExp (t • A i)).val) ∧ (∀ i t,
      Signature.scalar (cv,s) (h i t) = (Family.realUnitExp (t • Family.phaseSlope (cv,s) (A
      i))).val) := by
  choose h hd hp hq using fun i ↦ Family.skew_exp_lift (hs i)
  exact ⟨h, hd, hp, hq⟩

theorem signed_integrable_power {cv : Bool} {s : Signs} [MeasurableSpace (Unitary cv s)]
    [BorelSpace (Unitary cv s)] (μ : Measure (Unitary cv s)) [μ.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μ] (k : ℕ) :
    ∃ m : ℕ, 0 < m ∧ Integrable (fun x ↦ inverseSize (signedRegular (cv,s)) m x ^ 2 *
      BMSZ.Theory.Paper.JAMS.height unitaryMatrix x ^ (2*k)) μ := by
  haveI : LocallyCompactSpace (Unitary cv s) := signed_group_locally_compact (cv, s)
  haveI : SecondCountableTopology (Unitary cv s) := signed_group_second_countable (cv, s)
  haveI : SFinite μ := signed_measure_sfinite μ
  obtain ⟨A, hA, hB⟩ := signed_height_constant cv s
  exact inverse_power_for_growth (signedRegular (cv, s)) μ (signed_regular_proper (cv, s))
    (BMSZ.Theory.Paper.JAMS.height (unitaryMatrix (cv := cv) (z := s)))
    (signed_height_continuous cv s) (fun x ↦ (signed_height_positive x).le) A hA hB k

end BMSZ.Theory.Paper.JAMS
