import CombUnipotent.Cartans.RowCoordinates
import CombUnipotent.Cartans.MatrixFamily

/-! # Number and signs of the orientations of an integral Cartan term -/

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

variable {A : Component} {S : Source} (e : A.b.full = false)
  (hi : Function.Injective S.incl) (hp : Preserves S)

def count (A : Component) (S : Source) : ℕ :=
  if A.S.rank = S.rank then if S.rank = 0 then 1 else 2 else 0

def certified (e : A.b.full = false) (hi : Function.Injective S.incl) (hp : Preserves S) :
    {D : Refinement (rowOf A S hi) // D.size = count A S ∧ D.InCoordinates} := by
  by_cases h : A.S.rank = S.rank
  · rw [rowOf,dite_eq_left h,count,ite_eq_left h]
    have hb := (offEquiv (S := S) e (Fintype.equivOfCardEq h)).bijective
    let f := (offEquiv (S := S) e (Fintype.equivOfCardEq h)).toMonoidHom
    by_cases hz : S.rank = 0
    · rw [ite_eq_left hz]
      let D := (zero S hi hz).restrict f
      exact ⟨⟨Unit,_,⟨D.matching⟩⟩,Fintype.card_unit,fun _ ↦ hb⟩
    · rw [ite_eq_right hz]
      have hn : Nonempty S.K := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hz)
      let D := (positive S hi hp (Classical.choice hn)).restrict f
      exact ⟨⟨Bool,_,⟨D.matching⟩⟩,Fintype.card_bool,fun _ ↦ hb⟩
  · rw [rowOf,dite_eq_right h,count,ite_eq_right h]
    exact ⟨Refinement.empty,Fintype.card_eq_zero (α := Empty),Refinement.inCoordinates_empty⟩

def decompose (e : A.b.full = false) (hi : Function.Injective S.incl) (hp : Preserves S) :
    {D : Refinement (rowOf A S hi) // D.size = count A S} :=
  ⟨(certified e hi hp).val,(certified e hi hp).prop.1⟩

theorem inCoordinates : (decompose e hi hp).val.InCoordinates :=
  (certified e hi hp).prop.2

end EvenSources

namespace EvenReal

variable (t s r c d : ℕ) {A : Component} (e : A.b.full = false)

def refineMatrix (e : A.b.full = false) :
    Refinement (rowOf A (listSource t s r c d) (inducing_inj _ _ (sizesD t s r c d))) :=
  let F := family t s r c d e
  ⟨F.Z,F.row,F.matchRows⟩

theorem size_refineMatrix :
    (refineMatrix t s r c d e).size = number t s r c d A :=
  (family t s r c d e).size

theorem matrix_coordinates : (refineMatrix t s r c d e).InCoordinates :=
  fun z ↦ (toMatrix e ((family t s r c d e).correct z)).bijective

end EvenReal

end BMSZ.Counting.Cartans
