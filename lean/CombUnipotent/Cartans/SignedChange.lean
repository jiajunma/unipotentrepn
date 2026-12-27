import CombUnipotent.Cartans.RealCharts
import CombUnipotent.Cartans.BasePoint

/-! # Base points of an equivariant bijection with equal stabilizer weights -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

variable {G H Y Z : Type} [Group G] [Group H] {U : Z → Row G} {V : Y → Row H}

structure SignedChange (e : H ≃* G) (V : Y → Row H) (U : Z → Row G) where
  equiv : PointsOf V ≃ PointsOf U
  action (g : H) (x : PointsOf V) :
    equiv (PointsOf.move V g x) = PointsOf.move U (e g) (equiv x)
  value (g : H) (x : PointsOf V) :
    PointsOf.weight V g x = PointsOf.weight U (e g) (equiv x)

namespace CosetMatch
variable {j : G → H} {R : Row H} (E : CosetMatch j U R)

theorem move_equiv (g : G) (x : PointsOf U) :
    E.equiv (PointsOf.move U g x) = R.line.move (R.incl (j g)) (E.equiv x) :=
  E.action x.1 x.2 g

theorem weight_equiv (g : G) (x : PointsOf U) :
    PointsOf.weight U g x = R.line.weight (E.equiv x) (R.incl (j g)) :=
  E.local_eq x.1 x.2 g

def compare {e : G ≃* H} (F : CosetMatch id V R) (E : CosetMatch e U R) :
    SignedChange e.symm V U where
  equiv := F.equiv.trans E.equiv.symm
  action g x := by
    apply E.equiv.injective
    simp only [Equiv.trans_apply,Equiv.apply_symm_apply,move_equiv,MulEquiv.apply_symm_apply]
    rfl
  value g x := by
    rw [F.weight_equiv,E.weight_equiv]
    simp only [Equiv.trans_apply,Equiv.apply_symm_apply,MulEquiv.apply_symm_apply]
    rfl

end CosetMatch

namespace SignedChange

variable {e : H ≃* G} (D : SignedChange e V U)

def start (y : Y) := D.equiv ⟨y,(V y).line.origin⟩

def owner (y : Y) := (D.start y).1

def base (y : Y) : (U (D.owner y)).line.Points := (D.start y).2

theorem move_base (y : Y) (g : H) :
    D.equiv ⟨y,QuotientGroup.mk ((V y).incl g)⟩ =
    ⟨D.owner y,(U (D.owner y)).line.move ((U (D.owner y)).incl (e g)) (D.base y)⟩ := by
  rw [← Line.move_origin]
  exact D.action g ⟨y,(V y).line.origin⟩

theorem fixed_base (y : Y) (g : H) :
    (V y).line.move ((V y).incl g) (V y).line.origin = (V y).line.origin ↔
    (U (D.owner y)).line.move ((U (D.owner y)).incl (e g)) (D.base y) = D.base y := by
  have aux {X : Type} {B : X → Type} {x : X} (u v : B x) :
      Sigma.mk (β := B) x u = Sigma.mk x v ↔ u = v :=
    ⟨fun h ↦ eq_of_heq (Sigma.mk.inj h).2,congrArg (Sigma.mk x)⟩
  rw [Line.move_origin,← aux (B := fun z ↦ (V z).line.Points) (x := y),
    ← D.equiv.injective.eq_iff,move_base]
  exact aux (B := fun z ↦ (U z).line.Points) (x := D.owner y) _ _

end SignedChange

end BMSZ.Counting.Cartans
