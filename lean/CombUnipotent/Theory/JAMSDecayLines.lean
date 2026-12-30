import CombUnipotent.Theory.JAMSDecayEstimates

/-! # Line estimates and measure bounds for the two signed groups -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Analysis
open BMSZ.Theory.Paper.JAMS BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant
open BMSZ.Analysis.OpenCell.Induction Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator ComplexConjugate

theorem direction_inverse_time {H : Type} [Group H] [TopologicalSpace H] (h : ℝ → H) (hd :
    OpenCell.Compact.Direction h) (t : ℝ) :
    h (-t) = (h t)⁻¹ := by
  calc
    h (-t) = h (-t) * h t * (h t)⁻¹ := by rw [mul_inv_cancel_right]
    _ = (h t)⁻¹ := by rw [← hd.add, neg_add_cancel, hd.zero, one_mul]

theorem inverse_power_for_growth {H D : Type} [Group H] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace H] [FiniteDimensional ℝ D] [MeasurableSpace H] [OpensMeasurableSpace H]
    [MeasurableMul H] (B : H →* (D →L[ℝ] D)) (μ : Measure H) [μ.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μ] [SFinite μ] (hp : IsProperMap (Packing.graph B)) (L : H → ℝ) (hc
    : Continuous L) (hL : ∀ x, 0 ≤ L x) (A : ℝ) (hA : 0 ≤ A) (hB : ∀ x, L x ≤ Packing.size B x * A)
    (k : ℕ) :
    ∃ m : ℕ, 0 < m ∧ Integrable (fun x ↦ inverseSize B m x ^ 2 * L x ^ (2*k)) μ := by
  obtain ⟨n, hn⟩ := inverse_size_integrable B μ hp
  refine ⟨n + 1 + k, by omega, inverse_power_integrable B μ hp L hc A hA hL n k hn ?_⟩
  intro x
  exact inverse_power_square B L A hA hL n k x (inverse_power_growth B L A hA hL hB n k x)

theorem relative_inverse_power {H D : Type} [Group H] [NormedAddCommGroup D] [NormedSpace ℝ D] (B :
    H →* (D →L[ℝ] D)) (h : ℝ → H) (hi : ∀ t, h (-t) = (h t)⁻¹) (C : ℝ) (hC : 0 ≤ C) (hf : ∀ᶠ t in 𝓝
    (0 : ℝ), ‖B (h t) - 1‖ ≤ C * |t|) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, |inverseSize B m (h t * x) - inverseSize B m x| ≤ C
      * |t| * inverseSize B m x := by
  have hs := size_line_estimate B h hi C hC hf
  have hi' := inverse_line_estimate B h hi C hC hs
  exact relative_power_line B h C hC hi' m

theorem signed_group_locally_compact (g : GroupLabel) :
    LocallyCompactSpace ↥(Signature.group g) := by
  haveI : LocallyCompactSpace (Signature.Sq g) :=
    inferInstanceAs (LocallyCompactSpace (Signature.Axis g → Signature.Axis g → ℂ))
  haveI : LocallyCompactSpace (Signature.Sq g)ˣ :=
    Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  exact (CompactRow.signature_group_closed g).locallyCompactSpace

theorem signed_group_second_countable (g : GroupLabel) :
    SecondCountableTopology ↥(Signature.group g) := by
  letI : SecondCountableTopology (Signature.Sq g) :=
    inferInstanceAs (SecondCountableTopology (Signature.Axis g → Signature.Axis g → ℂ))
  letI : SecondCountableTopology (Signature.Sq g)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  letI : SecondCountableTopology (Signature.Sq g)ˣ :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  letI : SecondCountableTopology ℂᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  letI : SecondCountableTopology ℂˣ :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

theorem signed_height_constant (cv : Bool) (s : Signs) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : Unitary cv s, BMSZ.Theory.Paper.JAMS.height unitaryMatrix x ≤
      Packing.size (signedRegular (cv, s)) x * A := by
  refine ⟨1 + (((s.1 + s.2) : ℕ) : ℝ) * (((s.1 + s.2) : ℕ) : ℝ) *
    (2 * ‖(1 : Signature.Sq (cv, s))‖), by positivity, fun x ↦ signed_height_bound x⟩

theorem signed_line_size (g : GroupLabel) (h : ℝ → Signature.group g) (hd :
    OpenCell.Compact.Direction h) (A : Signature.Sq g) (ha : ∀ t, Signature.projection g (h t) =
    (Family.realUnitExp (t • A)).val) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, |Packing.size (signedRegular g) (h t * x) -
      Packing.size (signedRegular g) x| ≤ C * |t| * Packing.size (signedRegular g) x := by
  have hi (t : ℝ) : h (-t) = (h t)⁻¹ := by
    calc
      h (-t) = h (-t) * h t * (h t)⁻¹ := by
        rw [mul_inv_cancel_right]
      _ = (h t)⁻¹ := by
        rw [← hd.add, neg_add_cancel, hd.zero, one_mul]
  obtain ⟨C, hC, hf⟩ := signed_exponential_bound g A
  refine ⟨C, hC, size_line_estimate (signedRegular g) h hi C hC ?_⟩
  filter_upwards [hf] with t ht
  have he := regular_difference_norm (D := Signature.Sq g)
    (signedRegular g (h t)) (Signature.projection g (h t))
    (fun y ↦ signed_regular_apply (h t) y)
  rw [ha] at he
  exact he.trans ht

theorem signed_measure_sfinite {cv : Bool} {s : Signs} [MeasurableSpace (Unitary cv s)] [BorelSpace
    (Unitary cv s)] (μ : Measure (Unitary cv s)) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts
    μ] [LocallyCompactSpace (Unitary cv s)] [SecondCountableTopology (Unitary cv s)] :
    SFinite μ := by
  haveI : SigmaCompactSpace (Unitary cv s) := inferInstance
  haveI : SigmaFinite μ := inferInstance
  infer_instance

theorem signed_regular_proper (g : GroupLabel) :
    IsProperMap (Packing.graph (signedRegular g)) := by
  exact signed_graph_of_units g (signed_units_proper g)

end BMSZ.Theory.Paper.JAMS
