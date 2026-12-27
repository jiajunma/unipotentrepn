import CombUnipotent.Cartans.SourceLines

/-! # Faithfulness of the inducing subgroups in the six Cartan lists -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

theorem join_inj {I J G H : Type} [Group G] [Group H]
    {f : G →* SignedPerm I} {g : H →* SignedPerm J}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (Wreath.join f g) :=
  Roots.blocks_injective.comp (prod_inj hf hg)

theorem paired_inj (t : ℕ) : Function.Injective (paired t).incl := Subtype.val_injective

theorem append_inj {S : Source} (hi : Function.Injective S.incl) (col side : Bool) (z : ℕ) :
    Function.Injective (S.append col side z).incl :=
  join_inj hi (show Function.Injective (MonoidHom.id (SignedPerm (Fin z))) from Function.injective_id)

theorem ordinary_inj {S : Source} (hi : Function.Injective S.incl) (col : Bool) (z : ℕ) :
    Function.Injective (S.ordinaryBlock col z).incl :=
  join_inj hi (show Function.Injective (permute (I := Fin z)) from
    fun _ _ he ↦ congrArg SignedPerm.π he)

theorem attach_inj {S : Source} (hi : Function.Injective S.incl) (col : Bool)
    (m : Wreath.Layout) (k : m.Size) : Function.Injective (m.attach S col k).incl := by
  cases m with
  | absent => exact hi
  | same r => exact append_inj (append_inj hi col r k.1) col r k.2
  | across _ => exact ordinary_inj hi col k

theorem inducing_inj (C R : Wreath.Layout) (k : Sizes C R) :
    Function.Injective (inducing C R k).incl :=
  attach_inj (attach_inj (paired_inj k.1) true C k.2.1) false R k.2.2

theorem bSource_inj (k : Parameters .Bplus) : Function.Injective (bSource k).incl :=
  append_inj (append_inj (ordinary_inj (paired_inj k.1) false k.2.2)
    true true k.2.1.1) true true k.2.1.2

theorem star_inj (n : ℕ) : Function.Injective (intoStar (Fin n)) := by
  intro x y h
  have he := congrArg Subtype.val h
  rw [intoStar_apply,intoStar_apply] at he
  exact Subtype.ext (mul_left_cancel (mul_right_cancel he))

theorem dMap_inj (t a : ℕ) : Function.Injective (dMap t a) := by
  intro x y h
  have he := congrArg Subtype.val h
  rw [dFrame_apply,dFrame_apply] at he
  exact ordinary_inj (paired_inj t) true a (mul_left_cancel (mul_right_cancel he))

def lineOf (S : Source) (hi : Function.Injective S.incl) : Line (SignedPerm S.K) where
  K := S.G
  incl := S.incl
  inj := hi
  sign := S.χ

def starLine (n : ℕ) : Line (even (Letters n)) where
  K := Paired.H (Fin n)
  incl := intoStar (Fin n)
  inj := star_inj n
  sign := eta

def dLine (t a : ℕ) : Line (even (dSource t a).K) where
  K := (dSource t a).G
  incl := dMap t a
  inj := dMap_inj t a
  sign := (dSource t a).χ

end BMSZ.Counting.Cartans
