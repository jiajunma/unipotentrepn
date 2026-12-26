import CombUnipotent.JInduction.Inputs

/-! # Truncated induction from full and even signed factors -/

noncomputable section

namespace BMSZ.Counting.JInduction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open DualPart Orbit Symbols Paired
variable {p q : Weyl.Pair} {I J : Type} [Fintype I] [Fintype J] {l r : Bool}

namespace Input
variable (S : Input p l) (T : Input q r)

theorem card : Fintype.card S.K = p.1.card + p.2.card := by
  rw [← Fintype.card_congr S.frame, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

def outputFrame : Alphabet (joinRows p q) ≃ S.K ⊕ T.K :=
  Fintype.equivOfCardEq (by
    simp only [Alphabet, Fintype.card_sum, Fintype.card_fin, card, joinRows, addRows_card]
    omega)

abbrev intoSigned := join S.incl T.incl

abbrev jointAction := product S.action T.action

abbrev output := signedLabel (joinRows p q) (S.outputFrame T)

theorem output_degree :
    First (occurrence (MonoidHom.id _) (S.output T)) (b p + b q) := by
  rw [← b_join]
  exact signed_degree _ _

theorem over_signed :
    0 < finrank ℂ ((S.jointAction T).IntertwiningMap ((S.output T).comp (S.intoSigned T))) := by
  let M := signedLabel p S.frame
  let N := signedLabel q T.frame
  have hs : (product M N).IsIrreducible :=
    product_simple M N (label_simple _ _ _) (label_simple _ _ _)
  have h1 : 0 < finrank ℂ ((S.jointAction T).IntertwiningMap
      ((product M N).comp (S.incl.prodMap T.incl))) :=
    product_over (M := M) (N := N) S.over T.over
  have h2 : 0 < finrank ℂ ((product M N).IntertwiningMap ((S.output T).comp Roots.blocks)) := by
    have he := block_leading (Equiv.refl (S.K ⊕ T.K)) S.frame T.frame (S.outputFrame T)
      (Source.part p.1) (Source.part p.2) (Source.part q.1) (Source.part q.2)
      (Source.part (joinRows p q).1) (Source.part (joinRows p q).2)
      (by rw [target_pair p, target_pair q, target_pair, b_join])
    rw [target_pair p, target_pair q, target_pair, ite_eq_left rfl] at he
    have hb : block (Equiv.refl (S.K ⊕ T.K)) =
        Roots.blocks (I := S.K) (J := T.K) := by
      ext x <;> rfl
    rw [hb] at he
    exact Nat.one_pos.trans_eq he.symm
  exact h1.trans_le (through (S.incl.prodMap T.incl) (S.jointAction T)
    (C := (S.output T).comp Roots.blocks) hs h2)

theorem signed_j : IsJ (S.intoSigned T) (MonoidHom.id _) (S.jointAction T) (S.output T)
    (b p + b q) :=
  IsJ.of_positive (join_inj S.inj T.inj) Function.injective_id
    (product_simple _ _ S.simple T.simple) (label_simple _ _ _)
    (S.first.product_first T.first) (S.output_degree T) (S.over_signed T)

section Even

variable (A : Input p false) (B : Input q false)

theorem even_incl (x : A.G) : parity (A.incl x) = 1 :=
  ((A.image _).mp ⟨x,rfl⟩).resolve_left Bool.false_ne_true

def intoEven : A.G × B.G →* even (A.K ⊕ B.K) :=
  (A.intoSigned B).codRestrict (even _) (by
    rintro ⟨x,y⟩
    change parity (Roots.blocks (A.incl x, B.incl y)) = 1
    rw [Roots.blocks_parity, A.even_incl, B.even_incl, one_mul])

theorem even_j (h : (joinRows p q).2.card < (joinRows p q).1.card) :
    IsJ (A.intoEven B) (even _).subtype (A.jointAction B) (down (A.output B)) (b p + b q) := by
  refine IsJ.of_positive ?_ Subtype.val_injective (product_simple _ _ A.simple B.simple)
    (strict_simple _ _ h) (A.first.product_first B.first) ?_ (A.over_signed B)
  · exact fun _ _ he ↦ join_inj A.inj B.inj (congrArg Subtype.val he)
  · rw [← b_join]
    exact strict_degree _ _ h

end Even

end Input

end BMSZ.Counting.JInduction
