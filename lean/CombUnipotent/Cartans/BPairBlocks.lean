import CombUnipotent.Cartans.BRepresentative
import CombUnipotent.Specht.CartanCoordinatesReal

/-! # Separating integral from half-integral complex pairs in type B -/

noncomputable section

namespace BMSZ.Counting.CartanB
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical

open Sum

variable {I J : Type}

abbrev pairGrouping (I J : Type) : Doubled I ⊕ Doubled J ≃ Doubled (I ⊕ J) :=
  (sumProdDistrib I J Bool).symm

theorem complexPair_join (I J : Type) :
    block (pairGrouping I J) (Lines.complexPair I, Lines.complexPair J) =
      Lines.complexPair (I ⊕ J) := by
  refine SignedPerm.ext (Equiv.ext ?_) (funext ?_)
  · rintro ⟨i|j,b⟩ <;> rfl
  · rintro ⟨i|j,b⟩ <;> rfl

/-- A two-block signed permutation is paired precisely when its restrictions are paired. -/
theorem blocks_paired (g : SignedPerm (Doubled I)) (h : SignedPerm (Doubled J)) :
    block (pairGrouping I J) (g,h) ∈ H (I ⊕ J) ↔ g ∈ H I ∧ h ∈ H J := by
  rw [← Lines.commute_pair,← Lines.commute_pair,← Lines.commute_pair,← complexPair_join]
  simp only [Commute, SemiconjBy, ← map_mul, (block_inj _).eq_iff,Prod.mk_mul_mk,Prod.mk.injEq]

def joinPairs (I J : Type) : H I × H J →* H (I ⊕ J) :=
  ((block (pairGrouping I J)).comp ((H I).subtype.prodMap (H J).subtype)).codRestrict
    (H (I ⊕ J)) fun x ↦ (blocks_paired x.1.val x.2.val).mpr ⟨x.1.property,x.2.property⟩

theorem joinPairs_injective : Function.Injective (joinPairs I J) := by
  rintro ⟨g,h⟩ ⟨a,b⟩ he
  have hh : (g.val,h.val) = (a.val,b.val) :=
    block_inj (pairGrouping I J) (congrArg Subtype.val he)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (Subtype.ext (congrArg Prod.snd hh))

private theorem pair_coloring (x : Doubled (I ⊕ J)) :
    coloring (pairGrouping I J) x = x.1.isRight := by
  rcases x with ⟨i|j,b⟩ <;> rfl

theorem joinPairs_range (g : H (I ⊕ J)) :
    (∃ x, joinPairs I J x = g) ↔ ∀ i, (onPairs _ g i).isRight = i.isRight := by
  have hf : Wreath.Fixes (coloring (pairGrouping I J)) g.val.π ↔
      ∀ i, (onPairs _ g i).isRight = i.isRight := by
    simp only [Wreath.Fixes,pair_coloring,pair_index]
    exact ⟨fun h i ↦ h (i,false),fun h z ↦ h z.1⟩
  rw [← hf,← block_range]
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩
    exact ⟨(a.val,b.val),rfl⟩
  · rintro ⟨⟨a,b⟩,he⟩
    have hh := (blocks_paired a b).mp (he.symm ▸ g.property)
    exact ⟨(⟨a,hh.1⟩,⟨b,hh.2⟩),Subtype.ext he⟩

theorem eta_joinPairs [Fintype I] [Fintype J] (x : H I × H J) :
    eta (joinPairs I J x) = eta x.1 * eta x.2 := by
  rw [eta_apply,Fintype.prod_sum_type]
  rfl

end BMSZ.Counting.CartanB
