import CombUnipotent.Cartans.RowCoordinates

/-! # The two index conditions for quaternionic Cartans in Proposition 6.13 -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

namespace IntegralTerms

variable {c d : Component} {P : YoungDiagram}
  (hp : Ranked c (P,P)) (hf : c.b.full = false) (u : Bool)

/-- The index changes only at the bad rank boundary in type C*. -/
def symplecticStarData (hg : d.b.full = true) (S : Source) (hi : Function.Injective S.incl) :
    {D : Refinement (symplecticRow hp hf u hg S hi) //
      D.size = (if d.S.rank = S.rank then if P.card = 0 then 1 else 2 else 0) ∧ D.InCoordinates} := by
  unfold symplecticRow
  by_cases h : d.S.rank = S.rank
  · rw [dite_eq_left h,ite_eq_left h]
    let f := Extension.first (Letters P.card) S.K
    have hφ : Function.Injective f := prod_inj (even _).subtype_injective Function.injective_id
    let e := (halfEquiv hp hf u).prodCongr
      (fullEquiv (S := S) hg (Fintype.equivOfCardEq h))
    let L := (starLine P.card).prod (lineOf S hi)
    by_cases hz : P.card = 0
    · rw [ite_eq_left hz]
      have : IsEmpty (Letters P.card) := by simp [Letters,Doubled,hz]
      let D := Extension.one L f hφ e Extension.first_surjective
      exact ⟨D.val,D.prop.1,Extension.one_coordinates _ _ _ _ _⟩
    · rw [ite_eq_right hz]
      let a : Letters P.card := (⟨0,Nat.pos_of_ne_zero hz⟩,false)
      let D := Extension.split L f hφ e (Extension.first_double a)
      exact ⟨D.val,D.prop,Extension.split_coordinates _ _ _ _ _⟩
  · rw [dite_eq_right h,ite_eq_right h]
    exact ⟨Refinement.empty,Fintype.card_eq_zero (α := Empty),Refinement.inCoordinates_empty⟩

def symplecticStar (hg : d.b.full = true) (S : Source) (hi : Function.Injective S.incl) :
    {D : Refinement (symplecticRow hp hf u hg S hi) //
      D.size = if d.S.rank = S.rank then if P.card = 0 then 1 else 2 else 0} :=
  let D := symplecticStarData hp hf u hg S hi
  ⟨D.val,D.prop.1⟩

/-- The simultaneous orientation disappears when either factor is empty in type D*. -/
def orthogonalStarData (hg : d.b.full = false) (t a : ℕ) :
    {D : Refinement (orthogonalRow hp hf u hg t a) //
      D.size = (if d.S.rank = (dSource t a).rank then
        if P.card = 0 ∨ d.S.rank = 0 then 1 else 2 else 0) ∧ D.InCoordinates} := by
  unfold orthogonalRow
  by_cases h : d.S.rank = (dSource t a).rank
  · rw [dite_eq_left h,ite_eq_left h]
    let f := bothEven (Letters P.card) (dSource t a).K
    let e := (halfEquiv hp hf u).prodCongr
      (offEquiv (S := dSource t a) hg (Fintype.equivOfCardEq h))
    let L := (starLine P.card).prod (dLine t a)
    by_cases hz : P.card = 0 ∨ d.S.rank = 0
    · rw [ite_eq_left hz]
      have he : IsEmpty (Letters P.card) ∨ IsEmpty (dSource t a).K := by
        rcases hz with hl|hr
        · left
          simp [Letters,Doubled,hl]
        · exact Or.inr (Fintype.card_eq_zero_iff.mp (h.symm.trans hr))
      let D := Extension.one L f both_injective e (both_bijective he).2
      exact ⟨D.val,D.prop.1,Extension.one_coordinates _ _ _ _ _⟩
    · rw [ite_eq_right hz]
      push Not at hz
      let x : Letters P.card := (⟨0,Nat.pos_of_ne_zero hz.1⟩,false)
      have hn : Nonempty (dSource t a).K :=
        Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (fun he ↦ hz.2 (h.trans he)))
      let y := Classical.choice hn
      let D := Extension.split L f both_injective e (joint_double (parity_flip x) (parity_flip y))
      exact ⟨D.val,D.prop,Extension.split_coordinates _ _ _ _ _⟩
  · rw [dite_eq_right h,ite_eq_right h]
    exact ⟨Refinement.empty,Fintype.card_eq_zero (α := Empty),Refinement.inCoordinates_empty⟩

def orthogonalStar (hg : d.b.full = false) (t a : ℕ) :
    {D : Refinement (orthogonalRow hp hf u hg t a) //
      D.size = if d.S.rank = (dSource t a).rank then
        if P.card = 0 ∨ d.S.rank = 0 then 1 else 2 else 0} :=
  let D := orthogonalStarData hp hf u hg t a
  ⟨D.val,D.prop.1⟩

end IntegralTerms

end BMSZ.Counting.Cartans
