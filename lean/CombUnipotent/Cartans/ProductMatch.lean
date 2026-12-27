import CombUnipotent.Cartans.ProductPoints
import CombUnipotent.Cartans.CosetMatch

/-! # Combining independent Cartan parameter comparisons -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

variable {G H A B Z Y : Type} [Group G] [Group H] [Group A] [Group B]

def paired (U : Z → Row G) (V : Y → Row H) (p : Z × Y) := (U p.1).prod (V p.2)

namespace CosetMatch

def spread (U : Z → Row G) (V : Y → Row H) :
    (Σ p, (paired U V p).line.Points) ≃
      (Σ z, (U z).line.Points) × (Σ y, (V y).line.Points) where
  toFun p :=
    let x := (U p.1.1).line.splitPoints (V p.1.2).line p.2
    (⟨p.1.1,x.1⟩,⟨p.1.2,x.2⟩)
  invFun q :=
    ⟨(q.1.1,q.2.1),((U q.1.1).line.splitPoints (V q.2.1).line).symm (q.1.2,q.2.2)⟩
  left_inv p := by
    exact congrArg (Sigma.mk p.1)
      (((U p.1.1).line.splitPoints (V p.1.2).line).symm_apply_apply p.2)
  right_inv q := by
    rcases q with ⟨⟨z,x⟩,y,v⟩
    simp only [Equiv.apply_symm_apply]

variable {j : G → A} {k : H → B} {U : Z → Row G} {V : Y → Row H} {R : Row A} {S : Row B}
  (E : CosetMatch j U R) (F : CosetMatch k V S)

def productPoints :
    (Σ p, (paired U V p).line.Points) ≃ (R.prod S).line.Points :=
  ((spread U V).trans (E.equiv.prodCongr F.equiv)).trans (R.line.splitPoints S.line).symm

theorem split_product (z : Z) (y : Y) (x : (paired U V (z,y)).line.Points) :
    R.line.splitPoints S.line (E.productPoints F ⟨(z,y),x⟩) =
      (E.equiv ⟨z,((U z).line.splitPoints (V y).line x).1⟩,
       F.equiv ⟨y,((U z).line.splitPoints (V y).line x).2⟩) :=
  Equiv.apply_symm_apply _ _

def product : CosetMatch (Prod.map j k) (paired U V) (R.prod S) where
  equiv := E.productPoints F
  action := by
    rintro ⟨z,y⟩ x ⟨g,h⟩
    apply (R.line.splitPoints S.line).injective
    erw [split_product,Line.split_move,Line.split_move,split_product]
    exact Prod.ext (E.action _ _ g) (F.action _ _ h)
  sign := by
    rintro ⟨z,y⟩ x ⟨g,h⟩ a b ha hb
    rw [← Line.weight_fixed _ ha,← Line.weight_fixed _ hb]
    erw [Line.split_weight,Line.split_weight,split_product]
    exact congrArg₂ (· * ·) (E.local_eq _ _ g) (F.local_eq _ _ h)

end CosetMatch

theorem Matched.product {j : G → A} {k : H → B} {U : Z → Row G} {V : Y → Row H}
    {R : Option (Row A)} {S : Option (Row B)} (e : Matched j U R) (f : Matched k V S) :
    Matched (Prod.map j k) (paired U V) (pairRows R S) := by
  cases R with
  | none =>
    have : IsEmpty Z := e
    exact (inferInstance : IsEmpty (Z × Y))
  | some r =>
    cases S with
    | none =>
      have : IsEmpty Y := f
      exact (inferInstance : IsEmpty (Z × Y))
    | some s =>
      obtain ⟨E⟩ := e
      obtain ⟨F⟩ := f
      exact ⟨E.product F⟩

end BMSZ.Counting.Cartans
