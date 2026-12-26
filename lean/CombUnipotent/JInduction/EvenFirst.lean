import CombUnipotent.JInduction.Definition
import CombUnipotent.Specht.RestrictedTests

/-! # First occurrences on the even signed subgroup -/

noncomputable section

namespace BMSZ.Counting.JInduction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open Paired DualPart
variable {I : Type} [Fintype I] {a c d n : ℕ}

theorem occurrence_even [Nonempty I] (e : Fin a ⊕ Fin c ≃ I)
    (p : Nat.Partition a) (q : Nat.Partition c) (d : ℕ) :
    occurrence (even I).subtype (evenLabel e p q) d =
      occurrence (MonoidHom.id _) (label e p q) d +
      occurrence (MonoidHom.id _) (label ((sumComm _ _).trans e) q p) d := by
  unfold occurrence evenLabel
  rw [hom_symm, (signed_cut I).hom, hom_same_char _ _ _
    (switch_label e ((sumComm _ _).trans e) p q), hom_symm (poly I d), hom_symm (poly I d)]
  rfl

theorem swap_degrees (p : Nat.Partition a) (q : Nat.Partition c) :
    b (target q p) < b (target p q) ↔ a < c := by
  simp only [b, partitionDiagram_card]
  omega

theorem even_first [Nonempty I] (e : Fin a ⊕ Fin c ≃ I)
    (p : Nat.Partition a) (q : Nat.Partition c) (h : c < a) :
    First (occurrence (even I).subtype (evenLabel e p q)) (b (target p q)) := by
  intro d hd
  rw [occurrence_even, (label_first e p q) _ hd, (label_first _ q p).lower
    (hd.trans_lt ((swap_degrees q p).mpr h)), add_zero]

/-- The off-diagonal restriction can have *two* first occurrences when
the two weights are equal. This is why the strict weight check is needed. -/
theorem equal_weight [Nonempty I] (e : Fin a ⊕ Fin a ≃ I)
    (p q : Nat.Partition a) :
    occurrence (even I).subtype (evenLabel e p q) (b (target p q)) = 2 := by
  have he : b (target p q) = b (target q p) := by
    simp only [b, partitionDiagram_card]
    omega
  rw [occurrence_even, (label_first e p q).at_degree, he, (label_first _ q p).at_degree]

theorem chosen_occurrence (p : Nat.Partition n) (i : Branch) (d : ℕ) :
    occurrence (even _).subtype (chosen p i) d =
      occurrence (MonoidHom.id _) (label (half _) p p) d := by
  rw [occurrence, ← coind_hom, hom_symm, hom_same_char _ _ _ (chosen_trace p i), hom_symm]
  rfl

theorem chosen_first (p : Nat.Partition n) (i : Branch) :
    First (occurrence (even _).subtype (chosen p i)) (b (target p p)) := by
  intro d hd
  rw [chosen_occurrence, (label_first _ p p) _ hd]

theorem chosen_lies_over (p : Nat.Partition n) (i : Branch) :
    finrank ℂ ((chosen p i).IntertwiningMap (evenLabel (half _) p p)) = 1 := by
  rw [evenLabel, ← coind_hom, hom_symm, hom_same_char _ _ _ (chosen_trace p i)]
  let := label_simple (half _) p p
  exact IsIrreducible.finrank_intertwiningMap_self _

end BMSZ.Counting.JInduction
