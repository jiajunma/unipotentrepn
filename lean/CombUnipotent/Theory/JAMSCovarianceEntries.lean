import CombUnipotent.Theory.JAMSSignedBlock
import CombUnipotent.Theory.JAMSUnitarySpans
import CombUnipotent.Theory.JAMSUnitaryKernel
import CombUnipotent.Theory.JAMSMatrixCommutator
import CombUnipotent.Theory.JAMSUnitContractions
import CombUnipotent.Theory.JAMSConjugateVelocity
import CombUnipotent.Theory.JAMSUnitaryReindex

/-! # Transport of the signed velocities and matrix coordinates -/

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

theorem covariant_coefficient_bound {G ι : Type} [TopologicalSpace G] [Fintype ι] (a : ι → G → ℂ)
    (h : ∀ i, Continuous (a i)) {C : Set G} (hC : IsCompact C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g ∈ C, ∀ i, ‖a i g‖ ≤ M := by
  have hc : Continuous (fun g ↦ ∑ i, ‖a i g‖) :=
    continuous_finsetSum _ (fun i _ ↦ (h i).norm)
  obtain ⟨M, hM⟩ := hC.bddAbove_image hc.continuousOn
  refine ⟨max 0 M, le_max_left _ _, ?_⟩
  intro g hg i
  apply le_trans (Finset.single_le_sum (f := fun j ↦ ‖a j g‖) (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i))
  exact le_trans (hM (Set.mem_image_of_mem _ hg)) (le_max_right _ _)

theorem covariant_columns {cv : Bool} {z : Signs} (g : Unitary cv z) (A : Signature.Sq (cv,z)) :
    unitaryColumns cv z (Signature.projection (cv,z) g * A * Signature.projection (cv,z) g⁻¹) =
      unitaryMatrix g * unitaryColumns cv z A * unitaryMatrix g⁻¹ := by
  rw [unitary_reindexed_mul, unitary_reindexed_mul] <;> rfl

theorem covariant_conjugate_velocity {cv : Bool} {z : Signs} (c : ℝ → Unitary cv z) (hc :
    OpenCell.Compact.Direction c) (A : Signature.Sq (cv,z)) (ha : HasDerivAt (Signature.projection
    (cv,z) ∘ c) A 0) (g : Unitary cv z) :
    HasDerivAt (Signature.projection (cv,z) ∘ (fun t ↦ g * c t * g⁻¹)) (Signature.projection
      (cv,z) g * A * Signature.projection (cv,z) g⁻¹) 0 := by
  exact matrix_conjugate_velocity (Signature.projection (cv, z)) hc ha g

theorem covariant_entry_coefficients {n : ℕ} (A B : Mat n) (i j : Fin n) :
    A * Matrix.single i j (1:ℂ) * B = ∑ a, ∑ b, (A a i * B j b) • Matrix.single a b (1:ℂ) := by
  have h := matrix_unit_expansion (A * Matrix.single i j (1 : ℂ) * B)
  simp_rw [matrix_unit_sandwich] at h
  exact h.symm

theorem covariant_entry_continuous {cv : Bool} {z : Signs} (i j : Fin (z.1+z.2)) :
    Continuous (fun g : Unitary cv z ↦ unitaryMatrix g i j) := by
  let L : Signature.Sq (cv, z) →ₗ[ℝ] ℂ :=
    { toFun := fun a ↦ unitaryColumns cv z a i j
      map_add' := by
        intro a b
        simp [unitaryColumns, Matrix.add_apply]
      map_smul' := by
        intro r a
        simp [unitaryColumns, Matrix.smul_apply] }
  exact L.toContinuousLinearMap.continuous.comp (unitary_projection_continuous (cv, z))

theorem covariant_line_velocity {cv : Bool} {z : Signs} (A : Signature.Sq (cv,z)) (hs : formSkew
    (cv,z) A) :
    ∃ c : ℝ → Unitary cv z, OpenCell.Compact.Direction c ∧ HasDerivAt (Signature.projection
      (cv,z) ∘ c) A 0 := by
  obtain ⟨c, hc, hm, _⟩ := skew_exp_lift hs
  refine ⟨c, hc, ?_⟩
  have he : Signature.projection (cv, z) ∘ c = fun t : ℝ ↦ (realUnitExp (t • A)).val := funext hm
  rw [he]
  exact real_exp_deriv A

theorem covariant_matrix_expansion {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (A : Mat (z.1+z.2)) (v : X.V) :
    matrixAction X d A v = ∑ i, ∑ j, A i j • d (generator i j) v := by
  have h := congrArg (fun T ↦ matrixAction X d T v) (matrix_unit_expansion A).symm
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] at h
  exact h

theorem covariant_signed_flow {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (hd : Differentiates unitaryMatrix X d) (c
    : ℝ → Unitary cv z) (hc : OpenCell.Compact.Direction c) (A : Signature.Sq (cv,z)) (ha :
    HasDerivAt (Signature.projection (cv,z) ∘ c) A 0) :
    WeakFlow (fun t ↦ operators X (c t)) (signedAction X d A) := by
  apply matrix_flow hd c hc (unitaryColumns cv z A)
  intro i j
  let L : Signature.Sq (cv,z) →ₗ[ℝ] ℂ :=
    { toFun := fun a ↦ unitaryColumns cv z a i j
      map_add' := by intros; simp [unitaryColumns, Matrix.add_apply]
      map_smul' := by intros; simp [unitaryColumns, Matrix.smul_apply] }
  exact direction_coordinate ha L.toContinuousLinearMap

theorem covariant_split {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d : Family.linear.U
    (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (g : Unitary cv z) (A B : Signature.Sq (cv,z)) (x : X.V)
    (hA : X.act g (signedAction X d A x) = signedAction X d (Signature.projection (cv,z) g * A *
    Signature.projection (cv,z) g⁻¹) (X.act g x)) (hB : X.act g (signedAction X d B x) =
    signedAction X d (Signature.projection (cv,z) g * B * Signature.projection (cv,z) g⁻¹) (X.act g
    x)) :
    X.act g (signedAction X d (A + Complex.I • B) x) = signedAction X d (Signature.projection
      (cv,z) g * (A + Complex.I • B) * Signature.projection (cv,z) g⁻¹) (X.act g x) := by
  simp only [Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc, map_add,
    map_smul, LinearMap.add_apply, LinearMap.smul_apply, hA, hB]

theorem covariant_transport_back {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} (g : Unitary
    cv z) (H T : Module.End ℂ X.V) (h : ∀ y, X.act g⁻¹ (H y) = T (X.act g⁻¹ y)) (x : X.V) :
    H (X.act g x) = X.act g (T x) := by
  have hp := congrArg (fun y ↦ X.act g y) (h (X.act g x))
  change (X.act g * X.act g⁻¹) (H (X.act g x)) = X.act g (T ((X.act g⁻¹ * X.act g) x)) at hp
  rw [← map_mul, ← map_mul, mul_inv_cancel, inv_mul_cancel, map_one] at hp
  simpa using hp

end BMSZ.Theory.Paper.JAMS
