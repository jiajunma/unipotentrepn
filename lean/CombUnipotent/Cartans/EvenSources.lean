import CombUnipotent.Cartans.TwoOrbits
import CombUnipotent.Cartans.Reindex

/-! # The inducing subgroups contained in the even signed group -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

namespace EvenSources
open Roots

def Preserves (S : Source) := ∀ x, S.incl x ∈ even S.K

theorem initial (t : ℕ) : Preserves (Source.paired t) :=
  fun x ↦ Paired.H_le x.prop

theorem symmetric {S : Source} (h : Preserves S) (col : Bool) (n : ℕ) :
    Preserves (S.ordinaryBlock col n) := by
  rintro ⟨g,x⟩
  change parity (blocks (S.incl g,permute x)) = 1
  rw [blocks_parity,mem_even.mp (h _),parity_permute,mul_one]

theorem badC (k : Sizes .absent (badRows .C)) : Preserves (badSource .C k) :=
  symmetric (initial k.1) false k.2.2

theorem badD (k : Sizes .absent (badRows .D)) : Preserves (badSource .D k) :=
  symmetric (initial k.1) false k.2.2

theorem goodM (k : Parameters .M) : Preserves (datum .M k) :=
  symmetric (symmetric (initial k.1) true k.2.1) false k.2.2

variable (S : Source) (hi : Function.Injective S.incl)

abbrev underlying := lineOf S hi

def positive (h : Preserves S) (a : S.K) :
    DoubleCosets id (fun z : Bool ↦
      (underlying S hi).orbit (even S.K) (Line.axis (flip a) z))
      ((underlying S hi).row (even S.K)) := by
  have : Nonempty S.K := ⟨a⟩
  exact (underlying S hi).twoOrbits (signed_cut _) h _ (parity_flip _)

def zero (h : S.rank = 0) :
    DoubleCosets id (fun _ : Unit ↦ (underlying S hi).orbit (even S.K) 1)
      ((underlying S hi).row (even S.K)) where
  chart _ := (underlying S hi).chart (even S.K) 1
  square _ _ := rfl
  apart _ _ _ _ _ _ := Subsingleton.elim _ _
  cover w := by
    change SignedPerm S.K at w
    have : IsEmpty S.K := Fintype.card_eq_zero_iff.mp h
    have hw : w ∈ even S.K := mem_even.mpr (by simp [parity_apply])
    refine ⟨(),⟨w,hw⟩,1,?_⟩
    change w * 1 * S.incl 1 = w
    simp

end EvenSources

end BMSZ.Counting.Cartans
