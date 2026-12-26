import CombUnipotent.Specht.EtaOrientation

/-! # The selected and complementary constituents at every paired rank -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Paired OAI.Saxl

variable {n : ℕ} (cartan : Bool) (p : Nat.Partition n)
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

abbrev selected := piece (youngMetric p) (direction (Fin n) cartan)
abbrev other := piece (youngMetric p) (-(direction (Fin n) cartan))

theorem selected_eta :
    inducedMultiplicity (embeddingH (Fin n) cartan) eta (selected cartan p) = 1 ∧
    inducedMultiplicity (embeddingH (Fin n) cartan) eta (other cartan p) = 0 := by
  let := specht_irreducible (partitionTableau p)
  exact direction_pair _ _

theorem selected_simple_pos [Nonempty (Fin n)] :
    (selected cartan p).IsIrreducible ∧ (other cartan p).IsIrreducible := by
  let := specht_irreducible (partitionTableau p)
  unfold selected other
  rcases direction_cases (I := Fin n) cartan with h|h
  · rw [h]
    exact (youngMetric p).simple_summands
  · rw [h,neg_neg]
    exact (youngMetric p).simple_summands.symm

theorem other_zero [IsEmpty (Fin n)] :
    (other cartan p).character = 0 := by
  let := specht_irreducible (partitionTableau p)
  have h : direction (Fin n) cartan = 1 := by
    simp [direction,alternate_parity]
  have hd : Subsingleton ((youngMetric p).part (-1)) := by
    rw [(youngMetric p).rank_zero.2]
    infer_instance
  unfold other
  rw [h]
  funext g
  have hh : (piece (youngMetric p) (-1)) g = 0 :=
    LinearMap.ext fun _ ↦ Subsingleton.elim (α := ↥((youngMetric p).part (-1))) _ _
  rw [character,hh,map_zero]
  rfl

theorem selected_empty [IsEmpty (Fin n)] :
    (selected cartan p).character = (evenLabel (half _) p p).character := by
  funext g
  rw [oriented_split _ _ cartan,show (piece (youngMetric p) (-(direction (Fin n) cartan))).character =
      0 from other_zero cartan p,Pi.zero_apply,add_zero]

theorem selected_simple : (selected cartan p).IsIrreducible := by
  cases isEmpty_or_nonempty (Fin n) with
  | inr h => exact (selected_simple_pos cartan p).1
  | inl h =>
    apply simple_of_end
    rw [← empty_pair (half _) p p]
    apply Nat.cast_injective (R := ℂ)
    rw [mean_hom,mean_hom,selected_empty]

theorem other_absent [IsEmpty (Fin n)]
    (σ : Representation ℂ (even (Doubled (Fin n))) V) :
    finrank ℂ (σ.IntertwiningMap (other cartan p)) = 0 := by
  apply Nat.cast_injective (R := ℂ)
  simp only [mean_hom,other_zero,Pi.zero_apply,zero_mul,mean_const,Nat.cast_zero]

end BMSZ.Counting.Wreath
