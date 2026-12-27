import CombUnipotent.Theory.GoodUnitaryFairDegree
import CombUnipotent.Theory.GoodUnitaryFairRoot
import CombUnipotent.Fock.Example

/-! # The three-box example on the weakly fair wall -/

noncomputable section

namespace BMSZ.Theory.GoodUnitary.Fair
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open scoped ComplexConjugate

/-- The signed blocks, top exponents, ordinary weights and dimensions
of the two Cartan eigenspaces, in that order. -/
def record {pq : Signs} (cv : Bool) (B : Blocks pq) :=
  (B.signs,List.ofFn B.exponent,List.ofFn (B.weight cv),B.degree,B.mixed)

theorem record_congr {pq rs : Signs} {B : Blocks pq} {C : Blocks rs}
    (h : B.signs = C.signs) (cv : Bool) : record cv B = record cv C := by
  rcases B with ⟨s,rfl,hp⟩
  rcases C with ⟨u,rfl,hq⟩
  change s = u at h
  subst u
  rfl

def firstThree : Blocks (2,1) :=
  ⟨[(1,0),(0,1),(1,0)],rfl,by simp [dimension]⟩

def middleTwo : Blocks (1,1) :=
  ⟨[(0,1),(1,0)],rfl,by simp [dimension]⟩

theorem three :
    record painting.cover (ofPUP painting) =
      ([(1,0),(0,1),(1,0)],[-2,0,2],[-1,0,1],1,2) := by
  refine (record_congr (C := firstThree) ?_ _).trans ?_
  · change columns painting.signData = _
    rw [UnitaryFock.signed]
    rfl
  · change record false firstThree = _
    decide +kernel

theorem middle :
    record painting.descend.cover (ofPUP painting.descend) =
      ([(0,1),(1,0)],[-1,1],[-1,0],0,1) := by
  refine (record_congr (C := middleTwo) ?_ _).trans ?_
  · change columns painting.descend.signData = _
    rw [painting.descend_eq,UnitaryFock.signed]
    rfl
  · rw [show painting.descend.cover = true from congrArg Prod.fst groups.2.1]
    decide +kernel

theorem middle_requires_cover :
    (∃ l, middleTwo.SquareRoot true l) ∧ ¬(∃ l, middleTwo.SquareRoot false l) := by
  rw [middleTwo.exists_root,middleTwo.exists_root]
  simp [TypeA.Good,required,Blocks.lengths,middleTwo,dimension]

end BMSZ.Theory.GoodUnitary.Fair
