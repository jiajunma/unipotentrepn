import CombUnipotent.Theory.JAMSOrdinaryFlow
import CombUnipotent.Theory.JAMSBlockCircle
import CombUnipotent.Theory.JAMSBlockCircleProofs
import CombUnipotent.Theory.JAMSBlockCircleIdentities

/-! # The compact block circle with its actual determinant phase -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal

open Matrix Family Analysis InducedUnitary Orbit RankTwo PolarPath
open UnitaryFock UnitaryFock.Covariant UnitaryFock.Covariant.Signature
open UnitaryFock.Opposition
open scoped Matrix.Norms.Operator Real

variable {cv : Bool} {z : Signs} {X : Action (Unitary cv z)}
  {d : Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V}

def signedAction (X : Action (Unitary cv z))
    (d : Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V) :
    Sq (cv, z) →ₗ[ℂ] Module.End ℂ X.V :=
  (matrixAction X d).comp
    (Matrix.reindexLinearEquiv ℂ ℂ finSumFinEquiv finSumFinEquiv).toLinearMap

theorem signed_entry (i j : Axis (cv, z)) :
    signedAction X d (single i j 1) =
      d (Quadratic.generator (finSumFinEquiv i) (finSumFinEquiv j)) := by
  change matrixAction X d (Matrix.reindex finSumFinEquiv finSumFinEquiv (single i j 1)) = _
  rw [entry_reindex]
  rfl

/-- Lift a compact velocity for either group, retaining the phase
even when the projected exponential closes before its lift. -/
theorem compact_signed_line (hd : Differentiates unitaryMatrix X d)
    (A : Sq (cv, z)) (ha : Aᴴ = -A)
    (hc : metric (cv, z) * A = A * metric (cv, z)) :
    ∃ c : ℝ → Unitary cv z, OpenCell.Compact.Direction c ∧
      (∀ t, ∃ k, c t = includeCompact (cv, z) k) ∧
      WeakFlow (fun t ↦ operators X (c t)) (signedAction X d A) ∧
      (∀ t, projection (cv, z) (c t) = NormedSpace.exp (t • A)) ∧
      ∀ t, scalar (cv, z) (c t) = NormedSpace.exp (t • phaseSlope (cv, z) A) := by
  have h : formSkew (cv, z) A := by rw [formSkew, ha, neg_neg, hc]
  obtain ⟨c, hdir, hm, hs⟩ := skew_exp_lift h
  refine ⟨c, hdir, ?_, ?_, hm, hs⟩
  · intro t
    apply in_compact_part
    rw [hm]
    exact positive_skew_line (z := z) A ha t
  · apply matrix_flow hd c hdir (unitaryColumns cv z A)
    intro i j
    let L : Sq (cv, z) →ₗ[ℝ] ℂ :=
      { toFun := fun a ↦ unitaryColumns cv z a i j
        map_add' := by intros; simp [Matrix.add_apply]
        map_smul' := by intros; simp [Matrix.smul_apply] }
    have he (t : ℝ) : unitaryMatrix (c t) = unitaryColumns cv z (realUnitExp (t • A)).val :=
      congrArg (unitaryColumns cv z) (hm t)
    simp_rw [he]
    exact direction_coordinate (real_exp_deriv A) L.toContinuousLinearMap

theorem compact_metric {g : GroupLabel} (k : compactPart g) :
    projection g (includeCompact g k) * metric g =
      metric g * projection g (includeCompact g k) := by
  apply compact_commutes_metric _ _ _ (metric_of_unitary (form_preserved _))
  obtain ⟨u, hu⟩ := k.property.2.1
  change k.val.1.val * k.val.1.valᴴ = 1
  rw [← hu]
  exact u.property.2

/-- Double speed makes the phase winding integral for every first block. -/
def firstVelocity (g : GroupLabel) : Sq g :=
  Matrix.diagonal (Sum.elim (fun _ : Fin g.2.1 ↦ (2 * Complex.I : ℂ))
    (fun _ : Fin g.2.2 ↦ 0))

theorem first_metric (g : GroupLabel) :
    firstVelocity g = Complex.I • (1 + metric g) :=
  first_projector

theorem first_exp_phase (g : GroupLabel) :
    NormedSpace.exp ((2 * π : ℝ) • phaseSlope g (firstVelocity g)) = 1 := by
  unfold phaseSlope firstVelocity
  rw [first_phase]
  split
  · exact circle_winding_return _
  · rw [smul_zero, ← Complex.exp_eq_exp_ℂ, Complex.exp_zero]

def firstTrace (X : Action (Unitary cv z))
    (d : Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V) : Module.End ℂ X.V :=
  ∑ i : Fin z.1, d (Quadratic.generator (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inl i)))

theorem first_action :
    signedAction X d (firstVelocity (cv, z)) = (2 * Complex.I : ℂ) • firstTrace X d := by
  unfold firstVelocity firstTrace
  rw [first_singles, map_smul, map_sum]
  apply congrArg ((2 * Complex.I : ℂ) • ·)
  exact Finset.sum_congr rfl (fun i _ ↦ signed_entry (X := X) (d := d) (.inl i) (.inl i))

theorem first_circle (hd : Differentiates unitaryMatrix X d) :
    ∃ c : ℝ → Unitary cv z, OpenCell.Compact.Direction c ∧
      Function.Periodic c (2 * π) ∧ (∀ (k : compactPart (cv, z)) t,
        includeCompact (cv, z) k * c t = c t * includeCompact (cv, z) k) ∧
      WeakFlow (fun t ↦ operators X (c t)) ((2 * Complex.I : ℂ) • firstTrace X d) := by
  have ha : (firstVelocity (cv, z))ᴴ = -firstVelocity (cv, z) := by
    rw [first_metric]
    exact imaginary_projector_skew _ (signature_metric_star _)
  have hh : metric (cv, z) * firstVelocity (cv, z) =
      firstVelocity (cv, z) * metric (cv, z) := by
    rw [first_metric]
    exact commute_projector _ _ rfl
  obtain ⟨c, hc, _, hf, hm, hs⟩ := compact_signed_line hd _ ha hh
  rw [first_action] at hf
  refine ⟨c, hc, ?_, ?_, hf⟩
  · have hone : c (2 * π) = 1 := by
      apply group_ext
      · rw [hm, map_one]
        exact first_projector_return
      · rw [hs, map_one]
        exact first_exp_phase _
    intro t
    rw [hc.add, hone, mul_one]
  · intro k t
    apply group_ext
    · rw [map_mul, map_mul, hm, first_metric]
      exact commute_projector_exp _ _ (commute_projector _ _ (compact_metric k)) _
    · rw [map_mul, map_mul, mul_comm]

end BMSZ.Theory.Paper.JAMS.Minimal
