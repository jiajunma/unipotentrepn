import CombUnipotent.Specht.RealTerms

/-! # The two sign strips of Proposition 7.3 preserve the exact signature -/

noncomputable section

namespace BMSZ.Counting.Matching
open Pieri
open OAI.Saxl Finset
open scoped Classical
variable {P Q R S : YoungDiagram} {a b n : ℕ}

open TypeA Orbit

def unitaryWeight (P : YoungDiagram) (T : Pair) : ℕ :=
  coreDim false T.1 * colDim T.1 T.2 * colDim T.2 P

abbrev UnitaryTerms (P : YoungDiagram) := Σ T : Pair, Fin (unitaryWeight P T)

def transposePair : Pair ≃ Pair where
  toFun T := (T.1.transpose,T.2.transpose)
  invFun T := (T.1.transpose,T.2.transpose)
  left_inv T := by simp
  right_inv T := by simp

theorem dim_transpose (P Q : YoungDiagram) :
    colDim P Q = rowDim P.transpose Q.transpose := by
  rw [column_dim,row_dim]
  exact if_congr (by simp [Vertical,Horizontal]) rfl rfl

theorem unitary_weight (P : YoungDiagram) (T : Pair) :
    unitaryWeight P T = realWeight P.transpose (transposePair T) := by
  rw [unitaryWeight,core_transpose,dim_transpose,dim_transpose]
  rfl

def transposeTerms (P : YoungDiagram) : UnitaryTerms P ≃ RealTerms P.transpose :=
  Equiv.sigmaCongr transposePair fun T ↦ finCongr (unitary_weight P T)

def unitaryTermsEquiv (P : YoungDiagram) : UnitaryTerms P ≃ UA P :=
  (transposeTerms P).trans ((realTermsEquiv _).trans (unitaryFlip _).symm)

instance (P : YoungDiagram) : Finite (UnitaryTerms P) :=
  Finite.of_equiv _ (unitaryTermsEquiv P).symm

/-- The r strip is added last. It contributes to p, and s contributes to q. -/
def indexSig (P : YoungDiagram) (T : Pair) : Signs :=
  (T.1.card/2 + (P.card - T.2.card),T.1.card/2 + (T.2.card - T.1.card))

theorem unitary_weights (x : UnitaryTerms P) :
    let D := (unitaryTermsEquiv P x).val
    D.countSym .dot = x.1.1.card ∧ D.countSym .r = P.card - x.1.2.card ∧
      D.countSym .s = x.1.2.card - x.1.1.card := by
  let u := unitaryTermsEquiv P x
  have hu : unitaryFlip P u = readReal (transposeTerms P x) :=
    (unitaryFlip P).apply_symm_apply _
  have hc : (unitaryFlip P u).core = x.1.1.transpose := hu ▸ read_core (transposeTerms P x)
  have he : (unitaryFlip P u).erase.val = x.1.2.transpose := hu ▸ read_erase (transposeTerms P x)
  have hd := (unitaryFlip P u).dot_card
  have hr := (unitaryFlip P u).d_card
  rw [hc,YoungDiagram.card_transpose] at hd
  rw [he,YoungDiagram.card_transpose,YoungDiagram.card_transpose] at hr
  change (flip u.val).countSym .dot = _ at hd
  change (flip u.val).countSym .d + _ = _ at hr
  rw [count_flip] at hd hr
  change u.val.countSym .dot = _ at hd
  change u.val.countSym .r + _ = _ at hr
  have ht := unitary_total u
  refine ⟨hd,Nat.eq_sub_of_add_eq hr,?_⟩
  change u.val.countSym .s = _
  omega

theorem unitary_sig (x : UnitaryTerms P) :
    TypeA.signature (unitaryTermsEquiv P x).val = indexSig P x.1 := by
  obtain ⟨hd,hr,hs⟩ := unitary_weights x
  rw [TypeA.signature,hd,hr,hs]
  rfl

abbrev UnitaryAt (P : YoungDiagram) (pq : Signs) :=
  {x : UnitaryTerms P // indexSig P x.1 = pq}

def unitaryAtEquiv (P : YoungDiagram) (pq : Signs) : UnitaryAt P pq ≃ UnitFixed P pq :=
  (unitaryTermsEquiv P).subtypeEquiv fun x ↦ by rw [unitary_sig]

end BMSZ.Counting.Matching
