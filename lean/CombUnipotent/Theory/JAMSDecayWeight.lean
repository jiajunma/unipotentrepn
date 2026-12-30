import CombUnipotent.Theory.JAMSDecayChoice

/-! # One decay weight for finitely many signed exponential lines -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Analysis
open BMSZ.Theory.Paper.JAMS BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant
open BMSZ.Analysis.OpenCell.Induction Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator ComplexConjugate

theorem unitary_decay_weight {cv : Bool} {s : Signs} [MeasurableSpace (Unitary cv s)] [BorelSpace
    (Unitary cv s)] (μ : Measure (Unitary cv s)) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts
    μ] {ι : Type} [Fintype ι] (h : ι → ℝ → Unitary cv s) (hd : ∀ i, OpenCell.Compact.Direction (h
    i)) (A : ι → Signature.Sq (cv,s)) (ha : ∀ i t, Signature.projection (cv,s) (h i t) =
    (Family.realUnitExp (t • A i)).val) (k : ℕ) :
    ∃ w : Unitary cv s → ℝ, Continuous w ∧ (∀ x, 0 < w x) ∧ (∀ d : ℝ, 0 < d → IsCompact {x | d ≤
      w x}) ∧ Integrable (fun x ↦ w x ^ 2 * BMSZ.Theory.Paper.JAMS.height unitaryMatrix x ^
      (2*k)) μ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i x, |w (h i t * x) - w x| ≤ C * |t| * w
      x := by
  obtain ⟨m, hm, hi⟩ := signed_integrable_power μ k
  have hu := signed_regular_proper (cv, s)
  exact ⟨inverseSize (signedRegular (cv, s)) m,
    inverse_size_continuous _ hu m, inverse_size_positive _ m,
    fun _ hδ ↦ inverse_size_compact _ hu hm hδ, hi,
    signed_common_relative h hd A ha m⟩

theorem unitary_decay_weight_lift {cv : Bool} {s : Signs} [MeasurableSpace (Unitary cv s)]
    [BorelSpace (Unitary cv s)] (μ : Measure (Unitary cv s)) [μ.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μ] {ι : Type} [Fintype ι] (A : ι → Signature.Sq (cv,s)) (hs : ∀ i,
    Family.formSkew (cv,s) (A i)) (k : ℕ) :
    ∃ h : ι → ℝ → Unitary cv s, (∀ i, OpenCell.Compact.Direction (h i)) ∧ (∀ i t,
      Signature.projection (cv,s) (h i t) = (Family.realUnitExp (t • A i)).val) ∧ (∀ i t,
      Signature.scalar (cv,s) (h i t) = (Family.realUnitExp (t • Family.phaseSlope (cv,s) (A
      i))).val) ∧ ∃ w : Unitary cv s → ℝ, Continuous w ∧ (∀ x, 0 < w x) ∧ (∀ d : ℝ, 0 < d →
      IsCompact {x | d ≤ w x}) ∧ Integrable (fun x ↦ w x ^ 2 * BMSZ.Theory.Paper.JAMS.height
      unitaryMatrix x ^ (2*k)) μ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i x, |w (h i t * x) - w
      x| ≤ C * |t| * w x := by
  obtain ⟨h,hd,ha,hs'⟩ := signed_family_lift A hs
  refine ⟨h,hd,ha,hs',?_⟩
  obtain ⟨m,hm,hi⟩ := signed_integrable_power μ k
  have hu := signed_regular_proper (cv,s)
  exact ⟨inverseSize (signedRegular (cv,s)) m,
    inverse_size_continuous _ hu m, inverse_size_positive _ m,
    fun _ hδ ↦ inverse_size_compact _ hu hm hδ, hi,
    signed_common_relative h hd A ha m⟩

end BMSZ.Theory.Paper.JAMS
