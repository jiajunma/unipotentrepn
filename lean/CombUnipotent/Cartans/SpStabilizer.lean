import CombUnipotent.Cartans.SpOrbits

/-! # The real stabilizer and sign for the two symplectic coordinate orders -/

noncomputable section

namespace BMSZ.Counting.CartanSp
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB
open scoped Classical

open Cartans

variable {I J U V L : Type} {t u c d l k : ℕ}

abbrev Blocks (I J U V L : Type) (k : ℕ) :=
  ((H I × H J) × ((SignedPerm U × SignedPerm V) × Perm L)) × Perm (Fin k)

def merge : Blocks I J U V L k →* Normal (I ⊕ J) ((U ⊕ V) ⊕ L) k :=
  ((joinPairs I J).prodMap (joinSplit U V L)).prodMap (MonoidHom.id _)

theorem merge_injective : Function.Injective
    (merge (I := I) (J := J) (U := U) (V := V) (L := L) (k := k)) :=
  prod_inj (prod_inj joinPairs_injective joinSplit_injective) Function.injective_id

theorem merge_range (x : Normal (I ⊕ J) ((U ⊕ V) ⊕ L) k) :
    (∃ z, merge z = x) ↔ x • base I J U V L = base I J U V L := by
  change _ ↔ expand x • base I J U V L = _
  rw [fixes_base,← joinPairs_range,← joinSplit_range]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨⟨z.1.1,rfl⟩,⟨z.1.2,rfl⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨((a,b),x.2),Prod.ext (Prod.ext ha hb) rfl⟩

theorem merge_sign [Fintype I] [Fintype J] (z : Blocks I J U V L k) :
    imSign _ _ _ (merge z) = eta z.1.1.1 * eta z.1.1.2 * ordinary true z.2 := by
  rw [imSign_eq]
  exact congrArg (· * ordinary true z.2) (eta_joinPairs z.1.1)

abbrev BadC (u l : ℕ) := badSource .C (u,(),l)
abbrev GoodC (t k c d : ℕ) := datum .C (t,k,(c,d))
abbrev BadM (t c d : ℕ) := badSource .M (t,(),(c,d))
abbrev GoodM (u k l : ℕ) := datum .M (u,k,l)

abbrev Domain (t u c d l k : ℕ) :=
  Blocks (Fin t) (Fin u) (Fin c) (Fin d) (Fin l) k

/-- Put the compact planes on the integral side in the linear group. -/
def blocksC (t u c d l k : ℕ) : (BadC u l).G × (GoodC t k c d).G ≃* Domain t u c d l k where
  toFun x := (((x.2.1.1.1,x.1.1),((x.2.1.2,x.2.2),x.1.2)),x.2.1.1.2)
  invFun y := ((y.1.1.2,y.1.2.2),(((y.1.1.1,y.2),y.1.2.1.1),y.1.2.1.2))
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Put the compact planes on the half-integral side in the genuine cover. -/
def blocksM (t u c d l k : ℕ) : (BadM t c d).G × (GoodM u k l).G ≃* Domain t u c d l k where
  toFun x := (((x.1.1.1,x.2.1.1),((x.1.1.2,x.1.2),x.2.2)),x.2.1.2)
  invFun y := (((y.1.1.1,y.1.2.1.1),y.1.2.1.2),((y.1.1.2,y.2),y.1.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem sign_C (x : (BadC u l).G × (GoodC t k c d).G) :
    imSign _ _ _ (merge (blocksC t u c d l k x)) =
      (BadC u l).χ x.1 * (GoodC t k c d).χ x.2 := by
  rw [merge_sign]
  change eta x.2.1.1.1 * eta x.1.1 * ordinary true x.2.1.1.2 =
    eta x.1.1 * 1 * (eta x.2.1.1.1 * ordinary true x.2.1.1.2 * (1*1) * (1*1))
  ring

theorem sign_M (x : (BadM t c d).G × (GoodM u k l).G) :
    imSign _ _ _ (merge (blocksM t u c d l k x)) =
      (BadM t c d).χ x.1 * (GoodM u k l).χ x.2 := by
  rw [merge_sign]
  change eta x.1.1.1 * eta x.2.1.1 * ordinary true x.2.1.2 =
    eta x.1.1.1 * (1*1) * (1*1) * (eta x.2.1.1 * ordinary true x.2.1.2 * 1)
  ring

end BMSZ.Counting.CartanSp
