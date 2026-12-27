import CombUnipotent.Cartans.Transport

/-! # The actual coset lines of a restricted induced representation -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

/-- A line on a subgroup presented by a faithful inclusion. -/
structure Line (W : Type) [Group W] where
  K : Type
  [group : Group K]
  [finite : Finite K]
  incl : K →* W
  inj : Function.Injective incl
  sign : K →* ℂ

attribute [instance] Line.group Line.finite

variable {W G : Type} [Group W] [Group G]

namespace Line
variable (L : Line W)

abbrev Points := W ⧸ L.incl.range

def representatives : L.Points × L.K ≃ W :=
  Equiv.ofBijective (fun p ↦ p.1.out * L.incl p.2) (by
    have he (x : L.Points) (k : L.K) :
        (QuotientGroup.mk (x.out * L.incl k) : L.Points) = x :=
      (QuotientGroup.mk_mul_of_mem x.out (show L.incl k ∈ L.incl.range from ⟨k,rfl⟩)).trans
        (Quotient.out_eq x)
    constructor
    · rintro ⟨x,k⟩ ⟨y,l⟩ h
      have hxy := (he x k).symm.trans ((congrArg QuotientGroup.mk h).trans (he y l))
      subst y
      exact Prod.ext rfl (L.inj (mul_left_cancel h))
    · intro w
      let x : L.Points := QuotientGroup.mk w
      have hw : (QuotientGroup.mk x.out : L.Points) = QuotientGroup.mk w := Quotient.out_eq x
      obtain ⟨k,hk⟩ := QuotientGroup.eq.mp hw
      exact ⟨(x,k),by change x.out * L.incl k = w; rw [hk,mul_inv_cancel_left]⟩)

abbrev induced := ind L.incl (characterLine L.sign)

def move (w : W) (x : L.Points) : L.Points := w • x

def Returns (x : L.Points) (w : W) (k : L.K) : Prop := x.out * L.incl k = w * x.out

theorem fixed (x : L.Points) (w : W) :
    L.move w x = x ↔ ∃ k, L.Returns x w k := by
  have h : L.move w x = QuotientGroup.mk (w * x.out) :=
    (congrArg (L.move w) (Quotient.out_eq x)).symm
  rw [h]
  constructor
  · intro he
    obtain ⟨k,hk⟩ := QuotientGroup.eq.mp ((Quotient.out_eq x).trans he.symm)
    exact ⟨k,by unfold Returns; rw [hk,mul_inv_cancel_left]⟩
  · rintro ⟨k,hk⟩
    rw [← show x.out * L.incl k = _ from hk,QuotientGroup.mk_mul_of_mem _
      (show L.incl k ∈ L.incl.range from ⟨k,rfl⟩)]
    exact Quotient.out_eq x

def weight (x : L.Points) (w : W) := cosetTerm L.incl (characterLine L.sign) w x.out

theorem weight_fixed {x : L.Points} {w : W} {k : L.K} (h : L.Returns x w k) :
    L.weight x w = L.sign k :=
  (term_eval L.incl _ L.inj w x.out k h).trans (line_char _ _)

theorem weight_moved {x : L.Points} {w : W} (h : L.move w x ≠ x) :
    L.weight x w = 0 :=
  term_zero _ _ _ _ (fun k he ↦ h ((L.fixed x w).mpr ⟨k,he⟩))

theorem fixed_formula [Finite W] [Fintype L.Points] (w : W) :
    L.induced.character w = ∑ x, L.weight x w := by
  rw [induced,CrossAction.ind_eq_coind]
  exact character_cosets _ _ (fun x : L.Points ↦ x.out) L.representatives (fun _ _ ↦ rfl) w

end Line

end BMSZ.Counting.Cartans
