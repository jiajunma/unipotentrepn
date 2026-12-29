import CombUnipotent.Theory.JAMSSingleWeight
import CombUnipotent.Theory.JAMSSingleWeightProofs
import CombUnipotent.Theory.JAMSCharacterIdeal
import CombUnipotent.Theory.JAMSFullKernel

/-! # The stable ideal at zero highest weight in the linear family -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.TrivialWeight

open UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Evaluation in the one-dimensional representation with zero Lie action. -/
def augmentation (n : ℕ) : Family.linear.U n →ₐ[ℂ] ℂ :=
  UniversalEnvelopingAlgebra.lift ℂ (0 : Family.linear.Lie n →ₗ⁅ℂ⁆ ℂ)

theorem augmentation_gen {n : ℕ} (x : Family.linear.Lie n) :
    augmentation n (ι ℂ x) = 0 := by
  rw [augmentation, lift_ι_apply]
  rfl

theorem ordered_weight_zero {n : ℕ} {xs : DualPart} (hs : xs.sum = n)
    (hl : xs.length ≤ 1) (x : Family.linear.Lie n) :
    Family.weight ((UnitaryLift.parameter xs).sort (· ≥ ·)) x = 0 := by
  rw [parameter_one_row hs hl]
  apply zero_weight
  cases n with
  | zero => exact fun i ↦ Fin.elim0 i
  | succ m =>
    rw [ordered_string]
    exact fun i ↦ string_entry i

/-- Once the invariant kernel is a full central kernel, any proper ideal
over the augmentation kernel equals it. The zero highest weight places
each Verma relation in the kernel of the augmentation. -/
theorem maximal_augmentation {n : ℕ} {l : List ℤ}
    (hw : ∀ x : Family.linear.Lie n, Family.weight l x = 0)
    (χ : TypeAPacket.Character (Family.linear.U n))
    (hk : Family.linear.kernel n l =
      {u | ∃ z : Subalgebra.center ℂ (Family.linear.U n), z.val = u ∧ χ z = 0}) :
    TypeAPacket.maximal (Family.duflo .linear n) χ = TwoSidedIdeal.ker (augmentation n) := by
  apply proper_over_character _ _ (TypeAPacket.maximal_spec _ _).1.1
  apply Family.le_maximal _ (character_proper _)
  intro z hz
  have hv : z.val ∈ Family.linear.kernel n l := by
    rw [hk]
    exact ⟨z, rfl, hz⟩
  exact (TwoSidedIdeal.mem_ker _).mpr (verma_le_augmentation hw _ augmentation_gen _ hv.2.2)

/-- The given action factors through the augmentation precisely when its
Lie action vanishes. The kernel in the statement is on the actual algebra. -/
theorem killed_at_zero {n : ℕ} {l : List ℤ}
    (hw : ∀ x : Family.linear.Lie n, Family.weight l x = 0)
    (χ : TypeAPacket.Character (Family.linear.U n))
    (hk : Family.linear.kernel n l =
      {u | ∃ z : Subalgebra.center ℂ (Family.linear.U n), z.val = u ∧ χ z = 0})
    {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (d : Family.linear.U n →ₐ[ℂ] Module.End ℂ V) :
    Family.Killed l d ↔ ∀ x : Family.linear.Lie n, d (ι ℂ x) = 0 := by
  rw [Family.killed_iff χ hk d, maximal_augmentation hw χ hk, Annihilator.ideal]
  constructor
  · intro he x
    apply (TwoSidedIdeal.mem_ker d).mp
    rw [he]
    exact (TwoSidedIdeal.mem_ker _).mpr (augmentation_gen x)
  · intro hz
    rw [action_of_zero_lie d hz (augmentation n) augmentation_gen]
    exact scalar_kernel _

end BMSZ.Theory.Paper.JAMS.TrivialWeight
