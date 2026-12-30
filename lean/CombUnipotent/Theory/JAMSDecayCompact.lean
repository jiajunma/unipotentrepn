import CombUnipotent.Theory.JAMSDecayBounds

/-! # The projection to units, compact level sets and polynomial bounds -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Analysis
open BMSZ.Theory.Paper.JAMS BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant
open BMSZ.Analysis.OpenCell.Induction Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator ComplexConjugate

theorem inverse_size_compact {H D : Type} [Group H] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace H] [FiniteDimensional ℝ D] (B : H →* (D →L[ℝ] D)) (hp : IsProperMap
    (Packing.graph B)) {m : ℕ} (hm : 0 < m) {d : ℝ} (hd : 0 < d) :
    IsCompact {x | d ≤ inverseSize B m x} := by
  have hK := hp.isCompact_preimage (isCompact_closedBall (0 : (D →L[ℝ] D) × (D →L[ℝ] D)) d⁻¹)
  apply hK.of_isClosed_subset (isClosed_le continuous_const (inverse_size_continuous B hp m))
  intro x hx
  change Packing.graph B x ∈ Metric.closedBall 0 d⁻¹
  rw [Metric.mem_closedBall, dist_zero_right]
  exact inverse_size_graph_bound B hm hd x hx

theorem inverse_size_drop_growth {H D : Type} [Group H] [NormedAddCommGroup D] [NormedSpace ℝ D] (B
    : H →* (D →L[ℝ] D)) (k n : ℕ) (x : H) :
    inverseSize B (n+1+k) x * Packing.size B x ^ k = inverseSize B (n+1) x := by
  rw [inverse_size_mul B (n + 1) k, mul_assoc, inverse_size_pow_cancel, mul_one]

theorem inverse_size_integrable {H D : Type} [Group H] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace H] [FiniteDimensional ℝ D] [MeasurableSpace H] [OpensMeasurableSpace H]
    [MeasurableMul H] (B : H →* (D →L[ℝ] D)) (μ : Measure H) [μ.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μ] [SFinite μ] (hp : IsProperMap (Packing.graph B)) :
    ∃ n : ℕ, Integrable (inverseSize B n) μ := by
  exact Packing.size_integrable B μ hp

theorem inverse_size_monotone {H D : Type} [Group H] [NormedAddCommGroup D] [NormedSpace ℝ D] (B :
    H →* (D →L[ℝ] D)) {m n : ℕ} (h : m ≤ n) (x : H) :
    inverseSize B n x ≤ inverseSize B m x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [inverse_size_mul]
  exact mul_le_of_le_one_right (inverse_size_positive B _ _).le (inverse_size_le_one B _ _)

theorem inverse_size_power_bound {H D : Type} [Group H] [NormedAddCommGroup D] [NormedSpace ℝ D] (B
    : H →* (D →L[ℝ] D)) (n : ℕ) (x : H) :
    inverseSize B (n+1) x ^ 2 ≤ inverseSize B n x := by
  have hle : inverseSize B (n + 1) x ≤ inverseSize B n x := by
    rw [inverse_size_mul]
    exact mul_le_of_le_one_right (inverse_size_positive B n x).le
      (inverse_size_le_one B 1 x)
  calc
    inverseSize B (n + 1) x ^ 2 =
        inverseSize B (n + 1) x * inverseSize B (n + 1) x := by
      rw [pow_two]
    _ ≤ inverseSize B (n + 1) x :=
      mul_le_of_le_one_right (inverse_size_positive B (n + 1) x).le
        (inverse_size_le_one B (n + 1) x)
    _ ≤ inverseSize B n x := hle

theorem inverse_size_weight_continuous {H D : Type} [Group H] [NormedAddCommGroup D] [NormedSpace ℝ
    D] [TopologicalSpace H] (B : H →* (D →L[ℝ] D)) (hp : IsProperMap (Packing.graph B)) (L : H → ℝ)
    (hL : Continuous L) (m k : ℕ) :
    Continuous (fun x : H ↦ inverseSize B m x ^ 2 * L x ^ (2*k)) := by
  exact ((inverse_size_continuous B hp m).pow 2).mul (hL.pow (2 * k))

theorem signed_coordinate_bound {cv : Bool} {s : Signs} (x : Unitary cv s) (i j : Fin (s.1+s.2)) :
    ‖unitaryMatrix x i j‖ + ‖unitaryMatrix x⁻¹ i j‖ ≤ Packing.size (signedRegular (cv, s)) x *
      (2 * ‖(1 : Signature.Sq (cv, s))‖) := by
  have h := (signed_matrix_entry_norm (Signature.projection (cv, s) x)
    (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)).trans (signed_projection_norm x)
  have h' := (signed_matrix_entry_norm (Signature.projection (cv, s) (x⁻¹))
    (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)).trans (signed_inverse_norm x)
  refine (add_le_add h h').trans_eq ?_
  ring

theorem signed_graph_continuous (g : GroupLabel)  :
    Continuous (Packing.graph (signedRegular g)) := by
  exact (signed_regular_continuous g).prodMk ((signed_regular_continuous g).comp continuous_inv)

theorem signed_pair_evaluation (g : GroupLabel)  :
    Continuous (fun P : (Signature.Sq g →L[ℝ] Signature.Sq g) × (Signature.Sq g →L[ℝ]
      Signature.Sq g) ↦ (P.1 1, MulOpposite.op (P.2 1))) := by
  exact (continuous_fst.clm_apply continuous_const).prodMk
    (MulOpposite.continuous_op.comp (continuous_snd.clm_apply continuous_const))

theorem signed_units_pair (g : GroupLabel)  :
    (fun P : (Signature.Sq g →L[ℝ] Signature.Sq g) × (Signature.Sq g →L[ℝ] Signature.Sq g) ↦
      (P.1 1, MulOpposite.op (P.2 1))) ∘ Packing.graph (signedRegular g) = (Units.embedProduct
      (Signature.Sq g)) ∘ (fun x : Signature.group g ↦ x.val.1) := by
  funext x
  apply Prod.ext
  · change signedRegular g x 1 = Signature.projection g x
    exact signed_regular_at_one x
  · change MulOpposite.op (signedRegular g (x⁻¹) 1) =
      MulOpposite.op (Signature.projection g (x⁻¹))
    rw [signed_regular_at_one]

theorem signed_height_positive {cv : Bool} {s : Signs} (x : Unitary cv s) :
    0 < height unitaryMatrix x := by
  unfold BMSZ.Theory.Paper.JAMS.height
  positivity

theorem signed_height_continuous (cv : Bool) (s : Signs) :
    Continuous (height (unitaryMatrix (cv := cv) (z := s))) := by
  have hc : ∀ (i j : Fin (s.1 + s.2)), Continuous (fun x : Unitary cv s ↦ unitaryMatrix x i j) := by
    intro i j
    change Continuous (fun x : Unitary cv s ↦
      Signature.projection (cv, s) x (finSumFinEquiv.symm i) (finSumFinEquiv.symm j))
    exact (continuous_apply _).comp ((continuous_apply _).comp
      (Family.unitary_projection_continuous (cv, s)))
  let f := fun (i j : Fin (s.1 + s.2)) (x : Unitary cv s) ↦
    ‖unitaryMatrix x i j‖ + ‖unitaryMatrix x⁻¹ i j‖
  have hf (i j : Fin (s.1 + s.2)) : Continuous (f i j) :=
    (hc i j).norm.add ((hc i j).comp continuous_inv).norm
  have hi (i : Fin (s.1 + s.2)) :=
    continuous_finsetSum (f := f i) Finset.univ (fun j _ ↦ hf i j)
  have hsum := continuous_finsetSum
    (f := fun (i : Fin (s.1 + s.2)) (x : Unitary cv s) ↦ ∑ j, f i j x)
    Finset.univ (fun i _ ↦ hi i)
  exact (show Continuous (fun _ : Unitary cv s ↦ (1 : ℝ)) from continuous_const).add hsum

theorem signed_units_proper (g : GroupLabel)  :
    IsProperMap (fun x : Signature.group g ↦ x.val.1) := by
  have : LocallyCompactSpace (Signature.Sq g) :=
    inferInstanceAs (LocallyCompactSpace (Signature.Axis g → Signature.Axis g → ℂ))
  have : LocallyCompactSpace (Signature.Sq g)ˣ :=
    Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  refine isProperMap_iff_isCompact_preimage.mpr ⟨signed_units_continuous g, fun K hK ↦ ?_⟩
  apply ((signed_graph_closed g).isCompact_preimage
    (hK.prod (CompactRow.ambient_compact (R := ℂ)))).of_isClosed_subset
      (hK.isClosed.preimage (signed_units_continuous g))
  exact fun x hx ↦ ⟨hx, signed_phase_range x⟩

end BMSZ.Theory.Paper.JAMS
