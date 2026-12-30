import CombUnipotent.Theory.JAMSDecayRepresentation

/-! # Projection bounds for both phases and inverse powers of the two-sided size -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Analysis
open BMSZ.Theory.Paper.JAMS BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant
open BMSZ.Analysis.OpenCell.Induction Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator ComplexConjugate

theorem inverse_size_continuous {H D : Type} [Group H] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace H] (B : H →* (D →L[ℝ] D)) (hp : IsProperMap (Packing.graph B)) (m : ℕ) :
    Continuous (inverseSize B m) := by
  exact ((Packing.size_continuous hp).pow m).inv₀ (fun x ↦ (pow_pos (Packing.size_pos B x) m).ne')

theorem inverse_size_graph_bound {H D : Type} [Group H] [NormedAddCommGroup D] [NormedSpace ℝ D] (B
    : H →* (D →L[ℝ] D)) {m : ℕ} (hm : 0 < m) {d : ℝ} (hd : 0 < d) (x : H) (h : d ≤ inverseSize B m
    x) :
    ‖Packing.graph B x‖ ≤ d⁻¹ := by
  have hl : Packing.size B x ^ m ≤ d⁻¹ := by
    change d ≤ (Packing.size B x ^ m)⁻¹ at h
    simpa only [inv_inv] using (inv_anti₀ hd h)
  have hsize : Packing.size B x ≤ Packing.size B x ^ m :=
    le_self_pow₀ (Packing.size_one B x) hm.ne'
  calc
    ‖Packing.graph B x‖ ≤ Packing.size B x := by
      change ‖Packing.graph B x‖ ≤ 1 + ‖Packing.graph B x‖
      exact le_add_of_nonneg_left zero_le_one
    _ ≤ Packing.size B x ^ m := hsize
    _ ≤ d⁻¹ := hl

theorem inverse_size_le_one {H D : Type} [Group H] [NormedAddCommGroup D] [NormedSpace ℝ D] (B : H
    →* (D →L[ℝ] D)) (m : ℕ) (x : H) :
    inverseSize B m x ≤ 1 := by
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (Packing.size_one B x))

theorem inverse_size_mul {H D : Type} [Group H] [NormedAddCommGroup D] [NormedSpace ℝ D] (B : H →*
    (D →L[ℝ] D)) (m n : ℕ) (x : H) :
    inverseSize B (m+n) x = inverseSize B m x * inverseSize B n x := by
  simp only [inverseSize, pow_add, mul_inv]

theorem inverse_size_positive {H D : Type} [Group H] [NormedAddCommGroup D] [NormedSpace ℝ D] (B :
    H →* (D →L[ℝ] D)) (m : ℕ) (x : H) :
    0 < inverseSize B m x := by
  exact inv_pos.mpr (pow_pos (Packing.size_pos B x) m)

theorem inverse_size_pow_cancel {H D : Type} [Group H] [NormedAddCommGroup D] [NormedSpace ℝ D] (B
    : H →* (D →L[ℝ] D)) (m : ℕ) (x : H) :
    inverseSize B m x * Packing.size B x ^ m = 1 := by
  exact inv_mul_cancel₀ (pow_pos (Packing.size_pos B x) m).ne'

theorem signed_graph_closed (g : GroupLabel)  :
    IsProperMap (fun x : Signature.group g ↦ x.val) := by
  exact (CompactRow.signature_group_closed g).isClosedEmbedding_subtypeVal.isProperMap

theorem signed_inverse_norm {g : GroupLabel} (x : Signature.group g)  :
    ‖Signature.projection g x⁻¹‖ ≤ Packing.size (signedRegular g) x * ‖(1 : Signature.Sq g)‖ := by
  have h : signedRegular g x⁻¹ (1 : Signature.Sq g) =
      Signature.projection g x⁻¹ := mul_one _
  rw [← h]
  exact ((signedRegular g x⁻¹).le_opNorm (1 : Signature.Sq g)).trans
    (mul_le_mul_of_nonneg_right
      (by
        rw [← Packing.size_inv (signedRegular g) x]
        exact Packing.norm_le _ _)
      (norm_nonneg _))

theorem signed_phase_range {g : GroupLabel} (x : Signature.group g)  :
    x.val.2 ∈ Set.range (_root_.Unitary.toUnits : _root_.unitary ℂ → ℂˣ) := by
  apply CompactRow.in_unitary_range
  have hs := Opposition.scalar_unit x
  change x.val.2.val * star x.val.2.val = 1 at hs
  exact ⟨(mul_comm _ _).trans hs, hs⟩

theorem signed_projection_norm {g : GroupLabel} (x : Signature.group g)  :
    ‖Signature.projection g x‖ ≤ Packing.size (signedRegular g) x * ‖(1 : Signature.Sq g)‖ := by
  have h : signedRegular g x 1 = Signature.projection g x := mul_one (Signature.projection g x)
  rw [← h]
  exact ((signedRegular g x).le_opNorm 1).trans
    (mul_le_mul_of_nonneg_right (Packing.norm_le (signedRegular g) x) (norm_nonneg _))

theorem signed_regular_apply {g : GroupLabel} (x : Signature.group g) (A : Signature.Sq g) :
    signedRegular g x A = Signature.projection g x * A := by rfl

theorem signed_regular_at_one {g : GroupLabel} (x : Signature.group g)  :
    signedRegular g x 1 = Signature.projection g x := by
  change Signature.projection g x * 1 = Signature.projection g x
  exact mul_one _

theorem signed_regular_continuous (g : GroupLabel)  :
    Continuous (signedRegular g) := by exact (ContinuousLinearMap.mul ℝ (Signature.Sq g)).continuous.comp (Family.unitary_projection_continuous g)

theorem signed_units_continuous (g : GroupLabel)  :
    Continuous (fun x : Signature.group g ↦ x.val.1) := by exact continuous_fst.comp continuous_subtype_val

theorem size_graph_difference {H D : Type} [Group H] [NormedAddCommGroup D] [NormedSpace ℝ D] (B :
    H →* (D →L[ℝ] D)) (x y : H) :
    |Packing.size B x - Packing.size B y| ≤ ‖Packing.graph B x - Packing.graph B y‖ := by
  change |(1 + ‖Packing.graph B x‖) - (1 + ‖Packing.graph B y‖)| ≤
    ‖Packing.graph B x - Packing.graph B y‖
  rw [add_sub_add_left_eq_sub]
  exact abs_norm_sub_norm_le _ _

theorem signed_matrix_entry_norm {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (i j :
    ι) :
    ‖A i j‖ ≤ ‖A‖ := by
  have h : ‖A i j‖₊ ≤ ‖A‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    apply le_trans (b := ∑ k, ‖A i k‖₊)
    · exact Finset.single_le_sum (f := fun k ↦ ‖A i k‖₊) (fun k _ ↦ zero_le) (Finset.mem_univ j)
    · exact Finset.le_sup (f := fun l ↦ ∑ k, ‖A l k‖₊) (Finset.mem_univ i)
  exact_mod_cast h

end BMSZ.Theory.Paper.JAMS
