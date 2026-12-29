import CombUnipotent.Theory.JAMSShearPath

/-! # Unitarity for zero Lie action over both matrix division rings -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Analysis UnitaryLift UniversalEnvelopingAlgebra Elimination

/-- Normalize the axes separately. Real norms multiply on the left
even in the quaternionic group. -/
theorem diagonal_normalization {ι R : Type} [Fintype ι] [DecidableEq ι]
    [NormedDivisionRing R] [NormedAlgebra ℝ R] [StarRing R]
    (hn : ∀ a : R, ‖a‖ = 1 → a ∈ _root_.unitary R) (u : ι → Rˣ) :
    ∃ (r : ι → ℝ) (v : ι → _root_.unitary R),
      Matrix.GeneralLinearGroup.diagonal u = diagonalPath R r 1 * diagonalPhase R v := by
  have hp (i : ι) : 0 < ‖(u i : R)‖ := norm_pos_iff.mpr (u i).ne_zero
  let v : ι → _root_.unitary R := fun i ↦ ⟨‖(u i : R)‖⁻¹ • (u i : R), hn _ (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hp i).le), inv_mul_cancel₀ (hp i).ne'])⟩
  refine ⟨fun i ↦ Real.log ‖(u i : R)‖, v, ?_⟩
  apply Units.ext
  rw [Units.val_mul, diagonalPath_val]
  change Matrix.diagonal (fun i ↦ (u i : R)) = _ * Matrix.diagonal (fun i ↦ (v i : R))
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [one_mul, Real.exp_log (hp i), ← Algebra.smul_def]
  exact (smul_inv_smul₀ (hp i).ne' (u i : R)).symm

/-- The diagonal compact subgroup realizes every operator of the original
action, with no assumption of connectedness on the division ring units. -/
theorem matrix_zero_lie {ι R : Type} [Fintype ι] [DecidableEq ι]
    [NormedDivisionRing R] [NormedAlgebra ℝ R] [StarRing R] [ContinuousStar R]
    [CompactSpace (_root_.unitary R)] {n : ℕ} {m : GL ι R → Mat n}
    {xs : DualPart} {X : Action (GL ι R)}
    (hn : ∀ a : R, ‖a‖ = 1 → a ∈ _root_.unitary R) (h : SpecialA m xs X)
    {d : Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V} (hd : Differentiates m X d)
    (hz : ∀ x : Family.linear.Lie n, d (UniversalEnvelopingAlgebra.ι ℂ x) = 0) : Unitarizable X := by
  have hφ : ∀ (i : ι) (v : ι → R) (hv : v i = 0), X.act (shear i v hv) = 1 := by
    intro i v hv
    have hsq := shear_square i v hv
    have ht := specialA_zero_on_direction h hd hz _ (shear_direction _ hsq) 1
    rw [shear_time_one] at ht
    exact ht
  refine specialA_compact_image h (diagonalPhase R) (Elimination.phase_continuous R) ?_
  intro g
  obtain ⟨u, hu⟩ := diagonal_image X.act hφ g
  obtain ⟨r, v, hv⟩ := diagonal_normalization hn u
  refine ⟨v, ?_⟩
  rw [hu, hv, map_mul, specialA_zero_on_direction h hd hz _ (diagonal_direction R r), one_mul]

theorem real_zero_lie {n : ℕ} {xs : DualPart} {X : Action (RealGL n)}
    (h : SpecialA realMatrix xs X) {d : Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V}
    (hd : Differentiates realMatrix X d)
    (hz : ∀ x : Family.linear.Lie n, d (UniversalEnvelopingAlgebra.ι ℂ x) = 0) : Unitarizable X :=
  matrix_zero_lie SplitCenter.unitary_of_real_norm h hd hz

theorem quaternion_zero_lie {n : ℕ} {xs : DualPart} {X : Action (QuaternionGL n)}
    (h : SpecialA quaternionMatrix xs X)
    {d : Family.linear.U (n + n) →ₐ[ℂ] Module.End ℂ X.V}
    (hd : Differentiates quaternionMatrix X d)
    (hz : ∀ x : Family.linear.Lie (n + n), d (UniversalEnvelopingAlgebra.ι ℂ x) = 0) : Unitarizable X :=
  matrix_zero_lie SplitCenter.unitary_of_quaternion_norm h hd hz

end BMSZ.Theory.Paper.JAMS
