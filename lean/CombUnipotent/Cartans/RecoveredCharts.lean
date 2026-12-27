import CombUnipotent.Cartans.SignedChange

/-! # Recovering double coset representatives from a signed change of coordinates -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

namespace SignedChange

variable {G H Y Z : Type} [Group G] [Group H] {U : Z → Row G} {V : Y → Row H}
  {e : H ≃* G} (D : SignedChange e V U) (h : ∀ y, Function.Bijective (V y).incl)

def recover (z : Z) (t : {y // D.owner y = z}) : (V t.val).line.Chart (U z).line := by
  obtain ⟨y,rfl⟩ := t
  let f := MulEquiv.ofBijective (V y).incl (h y)
  refine (V y).line.ofPoint ((U (D.owner y)).incl.comp (f.symm.trans e).toMonoidHom)
    (D.base y) ?_ ?_
  · intro v
    obtain ⟨g,rfl⟩ := f.surjective v
    simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.trans_apply,
      MulEquiv.symm_apply_apply]
    exact D.fixed_base y g
  · intro v
    obtain ⟨g,rfl⟩ := f.surjective v
    simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.trans_apply,
      MulEquiv.symm_apply_apply]
    exact D.value g ⟨y,(V y).line.origin⟩

theorem square (z : Z) (t : {y // D.owner y = z}) (g : H) :
    (D.recover h z t).map ((V t.val).incl g) = (U z).incl (e g) := by
  obtain ⟨y,rfl⟩ := t
  let f := MulEquiv.ofBijective (V y).incl (h y)
  exact congrArg (fun u ↦ (U (D.owner y)).incl (e u)) (f.symm_apply_apply g)

theorem representative (z : Z) (t : {y // D.owner y = z}) (v : (V t.val).W) :
    D.equiv ⟨t.val,QuotientGroup.mk v⟩ =
      ⟨z,(D.recover h z t).point v⟩ := by
  obtain ⟨g,rfl⟩ := (h t.val).2 v
  rw [move_base,Line.Chart.point,square]
  obtain ⟨y,rfl⟩ := t
  exact congrArg (Sigma.mk (D.owner y)) (congrArg
    ((U (D.owner y)).line.move ((U (D.owner y)).incl (e g)))
    (Quotient.out_eq (D.base y))).symm

def partition (z : Z) :
    DoubleCosets e (fun t : {y // D.owner y = z} ↦ V t.val) (U z) where
  chart := D.recover h z
  square := D.square h z
  apart t t' v w k he := by
    have hk : (D.recover h z t).point v = (D.recover h z t').point w :=
      ((U z).line.same _ _).mpr ⟨k,he⟩
    have hg := (D.representative h z t v).trans
      ((congrArg (Sigma.mk z) hk).trans (D.representative h z t' w).symm)
    exact Subtype.ext (congrArg Sigma.fst (D.equiv.injective hg))
  cover w := by
    obtain ⟨⟨y,p⟩,he⟩ := D.equiv.surjective ⟨z,QuotientGroup.mk w⟩
    have hv := D.representative h (D.owner y) ⟨y,rfl⟩ p.out
    erw [show (QuotientGroup.mk p.out : (V y).line.Points) = p from Quotient.out_eq p] at hv
    have hy : D.owner y = z := congrArg Sigma.fst (hv.symm.trans he)
    subst z
    have hg := eq_of_heq (Sigma.mk.inj (hv.symm.trans he)).2
    obtain ⟨k,hk⟩ := ((U (D.owner y)).line.same _ _).mp hg
    exact ⟨⟨y,rfl⟩,p.out,k,hk⟩

def charts : RealCharts e.symm U V D.owner := D.partition h

end SignedChange

end BMSZ.Counting.Cartans
