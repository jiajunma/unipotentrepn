import CombUnipotent.Cartans.Refinement

/-! # From orbit representatives to a matching of signed parameter spaces -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

variable {G H Y Z : Type} [Group G] [Group H] {j : G ≃* H} {a : Y → Z}
  {U : Z → Row G} {V : Y → Row H}

abbrev PointsOf (U : Z → Row G) := Σ z, (U z).line.Points

namespace PointsOf

def move (U : Z → Row G) (g : G) (x : PointsOf U) : PointsOf U :=
  ⟨x.1,(U x.1).line.move ((U x.1).incl g) x.2⟩

def weight (U : Z → Row G) (g : G) (x : PointsOf U) :=
  (U x.1).line.weight x.2 ((U x.1).incl g)

def collect (V : Y → Row H) (a : Y → Z) :
    (Σ z, PointsOf (fun y : {y // a y = z} ↦ V y.val)) ≃ PointsOf V where
  toFun p := ⟨p.2.1.val,p.2.2⟩
  invFun x := ⟨a x.1,⟨x.1,rfl⟩,x.2⟩
  left_inv := by rintro ⟨_,⟨y,rfl⟩,v⟩; rfl
  right_inv _ := rfl

end PointsOf

/-- Representatives inside each real Weyl orbit. The assertions concern the
intersection subgroup, its sign, and separation and coverage of double cosets. -/
def RealCharts (j : G ≃* H) (U : Z → Row G) (V : Y → Row H) (a : Y → Z) :=
  ∀ z, DoubleCosets j.symm (fun y : {y // a y = z} ↦ V y.val) (U z)

namespace RealCharts

variable (D : RealCharts j U V a)

def equiv : PointsOf V ≃ PointsOf U :=
  (PointsOf.collect V a).symm.trans (Equiv.sigmaCongrRight fun z ↦ (D z).matching.equiv)

theorem action (g : G) (x : PointsOf V) :
    D.equiv (PointsOf.move V (j g) x) = PointsOf.move U g (D.equiv x) := by
  obtain ⟨y,p⟩ := x
  have h := (D (a y)).matching.action ⟨y,rfl⟩ p (j g)
  rw [MulEquiv.symm_apply_apply] at h
  exact congrArg (Sigma.mk (a y)) h

theorem value (g : G) (x : PointsOf V) :
    PointsOf.weight V (j g) x = PointsOf.weight U g (D.equiv x) := by
  obtain ⟨y,p⟩ := x
  have h := (D (a y)).matching.local_eq ⟨y,rfl⟩ p (j g)
  rw [MulEquiv.symm_apply_apply] at h
  exact h

theorem inverse (g : G) (x : PointsOf U) :
    D.equiv.symm (PointsOf.move U g x) = PointsOf.move V (j g) (D.equiv.symm x) := by
  apply D.equiv.injective
  rw [Equiv.apply_symm_apply,action,Equiv.apply_symm_apply]

theorem inverse_value (g : G) (x : PointsOf U) :
    PointsOf.weight U g x = PointsOf.weight V (j g) (D.equiv.symm x) := by
  rw [value,Equiv.apply_symm_apply]

end RealCharts

end BMSZ.Counting.Cartans
