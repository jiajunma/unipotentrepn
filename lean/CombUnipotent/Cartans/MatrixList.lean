import CombUnipotent.Cartans.MatrixOrbits
import CombUnipotent.Cartans.Reindex
import CombUnipotent.Cartans.LocalRows

/-! # The matrix embedding and the staged Cartan list have the same signed coordinates -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

namespace EvenReal

open Wreath.TypeD Wreath.TypeD.Lines
attribute [local instance] even_normal

variable (t s r c d : ℕ)

abbrev sizesD : Parameters .D := (t,(s,r),(c,d))
abbrev listSource := datum .D (sizesD t s r c d)

theorem rank : (listSource t s r c d).rank = 2*t+s+r+c+d := by
  change (((((Wreath.Source.paired t).append true false s).append true false r).append
    false false c).append false false d).rank = _
  simp
  omega

theorem signature : classicalSign .D (sizesD t s r c d) =
    (2*t + (c+d) + 2*r, 2*t + (c+d) + 2*s) := by
  simp [classicalSign,pairLengths,columns,rows,Layout.amount]

def letters : TypeD.Coordinates t s r c d ≃ (listSource t s r c d).K :=
  ((Equiv.sumAssoc _ _ _).symm.trans
    (Equiv.sumCongr (Equiv.sumAssoc _ _ _).symm (Equiv.refl _))).trans
      (Equiv.sumAssoc _ _ _).symm

def factors : Factors false t s r c d ≃* (listSource t s r c d).G where
  toFun x := ((((x.1,x.2.1.1),x.2.1.2),x.2.2.1.val),x.2.2.2.val)
  invFun y := (y.1.1.1.1,(y.1.1.1.2,y.1.1.2),⟨y.1.2,Subgroup.mem_top _⟩,⟨y.2,Subgroup.mem_top _⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable {t s r c d}

theorem letters_embed (x : Factors false t s r c d) :
    rename (letters t s r c d) (embed false t s r c d x) =
      (listSource t s r c d).incl (factors t s r c d x) := by
  refine SignedPerm.ext (Equiv.ext fun i ↦ ?_) (funext fun i ↦ ?_)
  · obtain ⟨i,rfl⟩ := (letters t s r c d).surjective i
    rw [rename_perm]
    rcases i with a | ((u | v) | (y | z)) <;> rfl
  · obtain ⟨i,rfl⟩ := (letters t s r c d).surjective i
    rw [rename_sign]
    rcases i with a | ((u | v) | (y | z)) <;> rfl

theorem factors_sign (x : Factors false t s r c d) :
    (listSource t s r c d).χ (factors t s r c d x) = TypeD.inducing false t s r c d x := by
  change ((((eta x.1 * Wreath.factor true false x.2.1.1) *
    Wreath.factor true false x.2.1.2) * Wreath.factor false false x.2.2.1.val) *
      Wreath.factor false false x.2.2.2.val) = _
  simp [TypeD.inducing,pairChar,Wreath.factor,power,Wreath.ordinary,barSign,mul_assoc]

def toList (t s r c d : ℕ) :
    (source t s r c d).Reindex
      (lineOf (listSource t s r c d) (inducing_inj _ _ (sizesD t s r c d))) where
  ambient := signedCongr (letters t s r c d)
  small := factors t s r c d
  incl := letters_embed
  sign := factors_sign

end EvenReal

end BMSZ.Counting.Cartans
