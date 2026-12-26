import CombUnipotent.Specht.EvenComplete
import CombUnipotent.CountingProof.CartanTransport

/-! # The two embeddings of the paired group in Counting (8.16) -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Paired OAI.Saxl

variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ (Perm I) V} (M : Metric ρ)

/-- With Cartan coordinates the abstract character is unchanged. -/
def embeddingH (I : Type) [Fintype I] (cartan : Bool) : H I →* even (Doubled I) :=
  if cartan then intoStar I else intoEven I

def direction (I : Type) [Fintype I] (cartan : Bool) : ℂ :=
  if cartan then parity (alternate I) else 1

theorem direction_eq (n : ℕ) (cartan : Bool) :
    direction (Fin n) cartan = if cartan then (-1:ℂ)^n else 1 := by
  simp [direction,alternate_parity]

theorem direction_cases (cartan : Bool) :
    direction I cartan = 1 ∨ direction I cartan = -1 := by
  unfold direction
  split
  · exact mul_self_eq_one_iff.mp (parity_sq _)
  · exact Or.inl rfl

theorem direction_pair [ρ.IsIrreducible] (cartan : Bool) :
    inducedMultiplicity (embeddingH I cartan) eta (piece M (direction I cartan)) = 1 ∧
    inducedMultiplicity (embeddingH I cartan) eta (piece M (-(direction I cartan))) = 0 := by
  cases cartan
  · exact M.eq_8_16
  · have hp : direction I true = Metric.shifted I 1 := (mul_one _).symm
    have hn : -direction I true = Metric.shifted I (-1) := (mul_neg_one _).symm
    rw [hp,show -Metric.shifted I 1 = Metric.shifted I (-1) from hp ▸ hn]
    exact ⟨(M.shifted_multiplicity 1).trans M.eq_8_16.1,
      (M.shifted_multiplicity (-1)).trans M.eq_8_16.2⟩

theorem full_conjugate (σ : Representation ℂ (SignedPerm (Doubled I)) V) (cartan : Bool) :
    inducedMultiplicity (embeddingH I cartan) eta (σ.comp (even _).subtype) =
      inducedMultiplicity (H I).subtype eta σ := by
  apply Nat.cast_injective (R := ℂ)
  rw [mean_mult,mean_mult]
  refine congrArg mean (funext fun h ↦ ?_)
  change σ.character (embeddingH I cartan h).val * _ = σ.character h.val * _
  cases cartan
  · rfl
  · change σ.character (intoStar I h).val * _ = _
    rw [intoStar_apply,char_conj]

variable {n a b : ℕ}

theorem even_eta (e : Fin a ⊕ Fin b ≃ Doubled (Fin n))
    (p : Nat.Partition a) (q : Nat.Partition b) (cartan : Bool) :
    inducedMultiplicity (embeddingH (Fin n) cartan) eta (evenLabel e p q) =
      if partitionDiagram p = partitionDiagram q then 1 else 0 :=
  (full_conjugate (label e p q) cartan).trans (eta_all e p q)

theorem oriented_split (e : Fin n ⊕ Fin n ≃ Doubled (Fin n)) (p : Nat.Partition n)
    (cartan : Bool) (g : even (Doubled (Fin n))) :
    (evenLabel e p p).character g =
      (piece (youngMetric p) (direction (Fin n) cartan)).character g +
      (piece (youngMetric p) (-(direction (Fin n) cartan))).character g := by
  change (label e p p).character g.val = _
  rw [frame_character,sum_summands (youngMetric p) g]
  rcases direction_cases (I := Fin n) cartan with h|h
  · rw [h]
  · rw [h,neg_neg,add_comm]

end BMSZ.Counting.Wreath
