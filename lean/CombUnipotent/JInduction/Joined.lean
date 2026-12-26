import CombUnipotent.JInduction.Peak
import CombUnipotent.JInduction.Expansion
import CombUnipotent.Cell.WeightBlock
import CombUnipotent.Specht.SourceTransport

/-! # Combining two signed column tests in the reflection subgroup -/

noncomputable section

namespace BMSZ.Counting.JInduction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open DualPart Orbit Symbols

variable {P Q R : YoungDiagram} {p q : Weyl.Pair} {n h : ℕ}
open Paired Roots
variable {S T : Source}

/-- External product, followed by the block inclusion into the full group. -/
def together (S T : Source) : Source where
  K := S.K ⊕ T.K
  G := S.G × T.G
  incl := join S.incl T.incl
  χ := pairChar S.χ T.χ

theorem test_empty_right (S : Source) (p : Weyl.Pair) :
    test (together S (Source.paired 0)) p = test S p := by
  have hz (g : H (Fin 0)) : g = 1 := Subtype.ext (empty_signed g.val)
  let : Unique (H (Fin 0)) := ⟨⟨1⟩,hz⟩
  let e := sumEmpty S.K (Doubled (Fin 0))
  refine Source.transport _ _ _ _ e (prodUnique S.G (H (Fin 0))) ?_ ?_
  · rintro ⟨g,x⟩
    change rename e (blocks (S.incl g,x.val)) = S.incl g
    refine SignedPerm.ext (Equiv.ext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
      obtain ⟨i|j,rfl⟩ := e.surjective k
    all_goals first | exact Fin.elim0 j.1 | rw [rename_perm]; rfl | rw [rename_sign]; rfl
  · rintro ⟨g,x⟩
    change S.χ g⁻¹ * eta x⁻¹ = S.χ g⁻¹
    rw [hz x, inv_one, map_one, mul_one]

theorem test_assoc (S T : Source) (s : Bool) (h : ℕ) (p : Weyl.Pair) :
    test ((together S T).append true s h) p = test (together S (T.append true s h)) p := by
  let e := sumAssoc S.K T.K (Fin h)
  refine Source.transport _ _ _ _ e (prodAssoc S.G T.G (SignedPerm (Fin h))) ?_ ?_
  · rintro ⟨⟨g,x⟩,y⟩
    change rename e (blocks (blocks (S.incl g,T.incl x),y)) = blocks (S.incl g,blocks (T.incl x,y))
    refine SignedPerm.ext (Equiv.ext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
      obtain ⟨(i|j)|l,rfl⟩ := e.surjective k
    all_goals first | rw [rename_perm]; rfl | rw [rename_sign]; rfl
  · rintro ⟨⟨g,x⟩,y⟩
    exact mul_assoc (S.χ g⁻¹) (T.χ x⁻¹) (Wreath.factor true s y⁻¹)

theorem add_empty (P : YoungDiagram) : addRows P ⊥ = P := by
  apply Pieri.rows_ext
  intro i
  rw [addRows_row, empty_len, add_zero]

theorem raise_join (p q : Weyl.Pair) (s : Bool) (h : ℕ) :
    raise s h (joinRows p q) = joinRows p (raise s h q) := by
  have ha (P Q : YoungDiagram) :
      addRows (addRows P Q) (single h) = addRows P (addRows Q (single h)) := by
    apply Pieri.rows_ext
    intro i
    simp only [addRows_row, add_assoc]
  cases s <;> simp [joinRows, raise, edit, partAt, ha]

theorem Peak.together_right (hs : Peak S p) (ht : Columns T q) :
    Peak (together S T) (joinRows p q) := by
  induction ht with
  | start =>
    rw [show joinRows p (⊥,⊥) = p by simp [joinRows, add_empty]]
    intro r hr
    rw [test_empty_right, hs _ hr]
  | @step T q _ s h ih =>
    rw [← raise_join]
    intro r hr
    rw [← test_assoc, ih.append s h r hr]

/-- Branching to two factors, tested by both column characters. -/
theorem product_test (S T : Source) {a c : ℕ} (e : Fin a ⊕ Fin c ≃ S.K ⊕ T.K)
    (P : Nat.Partition a) (Q : Nat.Partition c) :
    test (together S T) (partitionDiagram P, partitionDiagram Q) =
      ∑ i, ∑ j, ((signed S.K).tensor (signed T.K)).mult ((label e P Q).comp blocks) (i,j) *
        (test S (pair i) * test T (pair j)) := by
  rw [test, Source.mult_label _ e P Q]
  refine Eq.trans ?_ (tensor_test S T ((label e P Q).comp blocks))
  apply Nat.cast_injective (R := ℂ)
  rw [mean_mult, mean_mult]
  rfl

variable {I J : Type} [Fintype I] [Fintype J]

def reletter (S : Source) (d : S.K ≃ I) : Source where
  K := I
  G := S.G
  incl := (rename d).comp S.incl
  χ := S.χ

theorem reletter_test (S : Source) (d : S.K ≃ I) (p : Weyl.Pair) :
    test S p = test (reletter S d) p := by
  exact Source.transport _ _ p.1 p.2 d (Equiv.refl S.G) (fun _ ↦ rfl) (fun _ ↦ rfl)

theorem reletter_both (S T : Source) (d : S.K ≃ I) (e : T.K ≃ J) (p : Weyl.Pair) :
    test (together S T) p = test (together (reletter S d) (reletter T e)) p := by
  let f := sumCongr d e
  refine Source.transport _ _ p.1 p.2 f (Equiv.refl (S.G × T.G)) ?_ (fun _ ↦ rfl)
  rintro ⟨g,h⟩
  change rename f (blocks (S.incl g,T.incl h)) =
    blocks (rename d (S.incl g),rename e (T.incl h))
  refine SignedPerm.ext (Equiv.ext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
    obtain ⟨i|j,rfl⟩ := f.surjective k
  all_goals
    first | rw [rename_perm] | rw [rename_sign]
    simp [f]

end BMSZ.Counting.JInduction
