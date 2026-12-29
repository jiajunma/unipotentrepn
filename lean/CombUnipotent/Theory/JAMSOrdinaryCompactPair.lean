import CombUnipotent.Theory.JAMSOrdinaryFlow

/-! # Four compact velocities in a common block of the ordinary signature -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Family Orbit Minimal Quadratic
open UnitaryFock UnitaryFock.Covariant UnitaryFock.Covariant.Signature
open UnitaryFock.Opposition
open scoped Matrix.Norms.Operator Real

variable {z : Signs} {X : Action (Unitary false z)}
  {d : Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V}

theorem ordinary_diagonal (hd : Differentiates unitaryMatrix X d)
    (i : Axis (false, z)) :
    OrdinaryFlow X (Complex.I • d (generator (finSumFinEquiv i) (finSumFinEquiv i))) True := by
  rw [← block_entry, ← map_smul]
  apply ordinary_flow_of_skew hd _ (imaginary_entry_skew i)
  · rw [mul_smul_comm, smul_mul_assoc]
    exact congrArg (Complex.I • ·) (signed_single_commute Covariant.sign i i rfl)
  · intro _
    rw [coordinate_line_diagonal]
    exact coordinate_diagonal_period i

theorem ordinary_root_flows (hd : Differentiates unitaryMatrix X d)
    (i j : Axis (false, z)) (h : Covariant.sign i = Covariant.sign j) :
    OrdinaryFlow X (d (generator (finSumFinEquiv i) (finSumFinEquiv j)) -
      d (generator (finSumFinEquiv j) (finSumFinEquiv i))) False ∧
    OrdinaryFlow X (Complex.I • (d (generator (finSumFinEquiv i) (finSumFinEquiv j)) +
      d (generator (finSumFinEquiv j) (finSumFinEquiv i)))) False := by
  have h₁ : metric (false, z) * single i j 1 = single i j 1 * metric (false, z) :=
    signed_single_commute Covariant.sign i j h
  have h₂ : metric (false, z) * single j i 1 = single j i 1 * metric (false, z) :=
    signed_single_commute Covariant.sign j i h.symm
  rw [← block_entry, ← block_entry, ← map_sub, ← map_add, ← map_smul]
  constructor
  · apply ordinary_flow_of_skew hd _ (root_difference_skew i j) _ False.elim
    rw [mul_sub, sub_mul, h₁, h₂]
  · apply ordinary_flow_of_skew hd _ (root_imaginary_skew i j) _ False.elim
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h₁, h₂]

/-- The two indices have the same sign in the actual ordered basis.
The rank condition covers definite signatures as well. -/
theorem ordinary_compact_pair (hn : 3 ≤ z.1 + z.2)
    (hd : Differentiates unitaryMatrix X d) :
    ∃ i j : Fin (z.1 + z.2), i ≠ j ∧
      Covariant.sign (finSumFinEquiv.symm i) = Covariant.sign (finSumFinEquiv.symm j) ∧
      OrdinaryFlow X (Complex.I • d (generator i i)) True ∧
      OrdinaryFlow X (Complex.I • d (generator j j)) True ∧
      OrdinaryFlow X (d (generator i j) - d (generator j i)) False ∧
      OrdinaryFlow X (Complex.I • (d (generator i j) + d (generator j i))) False := by
  obtain ⟨i, j, hne, hs⟩ := two_in_one_block z.1 z.2 hn
  refine ⟨finSumFinEquiv i, finSumFinEquiv j, finSumFinEquiv.injective.ne hne, ?_,
    ordinary_diagonal hd i, ordinary_diagonal hd j, ordinary_root_flows hd i j hs⟩
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact hs

end BMSZ.Theory.Paper.JAMS
