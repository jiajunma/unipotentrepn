import CombUnipotent.Cartans.DoubleCoset
import CombUnipotent.Cartans.SourceLines

/-! # Signed homogeneous spaces of a product group -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

namespace Line

variable {A B : Type} [Group A] [Group B] (L : Line A) (M : Line B)

theorem same_pair (x y : A × B) :
    (QuotientGroup.mk x : (L.prod M).Points) = QuotientGroup.mk y ↔
    (QuotientGroup.mk x.1 : L.Points) = QuotientGroup.mk y.1 ∧
    (QuotientGroup.mk x.2 : M.Points) = QuotientGroup.mk y.2 := by
  rw [same,same,same]
  exact ⟨fun ⟨k,h⟩ ↦ ⟨⟨k.1,congrArg Prod.fst h⟩,⟨k.2,congrArg Prod.snd h⟩⟩,
    fun ⟨⟨a,ha⟩,⟨b,hb⟩⟩ ↦ ⟨(a,b),Prod.ext ha hb⟩⟩

def splitPoints : (L.prod M).Points ≃ L.Points × M.Points where
  toFun x := (QuotientGroup.mk x.out.1,QuotientGroup.mk x.out.2)
  invFun y := QuotientGroup.mk (y.1.out,y.2.out)
  left_inv x := by
    refine Eq.trans ?_ (Quotient.out_eq x)
    apply (same_pair L M _ _).mpr
    exact ⟨Quotient.out_eq _,Quotient.out_eq _⟩
  right_inv y := by
    have h := (same_pair L M _ (y.1.out,y.2.out)).mp (Quotient.out_eq _)
    exact Prod.ext (h.1.trans (Quotient.out_eq _)) (h.2.trans (Quotient.out_eq _))

theorem split_mk (a : A) (b : B) :
    L.splitPoints M (QuotientGroup.mk (a,b)) = (QuotientGroup.mk a,QuotientGroup.mk b) :=
  Prod.ext_iff.mpr ((same_pair L M _ (a,b)).mp (Quotient.out_eq _))

theorem split_move (x : (L.prod M).Points) (g : A × B) :
    L.splitPoints M ((L.prod M).move g x) =
      (L.move g.1 (L.splitPoints M x).1,M.move g.2 (L.splitPoints M x).2) := by
  have he : (L.prod M).move g x = QuotientGroup.mk (g * x.out) :=
    (congrArg ((L.prod M).move g) (Quotient.out_eq x)).symm
  rw [he,split_mk]
  rfl

theorem split_weight (x : (L.prod M).Points) (g : A × B) :
    (L.prod M).weight x g =
      L.weight (L.splitPoints M x).1 g.1 * M.weight (L.splitPoints M x).2 g.2 := by
  by_cases h : (L.prod M).move g x = x
  · obtain ⟨k,hk⟩ := ((L.prod M).fixed _ _).mp h
    have he := congrArg (L.splitPoints M) h
    rw [split_move,Prod.ext_iff] at he
    obtain ⟨a,ha⟩ := (L.fixed _ _).mp he.1
    obtain ⟨b,hb⟩ := (M.fixed _ _).mp he.2
    rw [weight_fixed _ hk,weight_fixed _ ha,weight_fixed _ hb]
    exact congrArg₂ (· * ·)
      (L.sign_independent (Quotient.out_eq _).symm (congrArg Prod.fst hk) ha)
      (M.sign_independent (Quotient.out_eq _).symm (congrArg Prod.snd hk) hb)
  · rw [weight_moved _ h]
    by_cases ha : L.move g.1 (L.splitPoints M x).1 = (L.splitPoints M x).1
    · have hb : M.move g.2 (L.splitPoints M x).2 ≠ (L.splitPoints M x).2 := by
        intro hb
        apply h
        apply (L.splitPoints M).injective
        rw [split_move,ha,hb]
      rw [weight_moved _ hb,mul_zero]
    · rw [weight_moved _ ha,zero_mul]

end Line

end BMSZ.Counting.Cartans
