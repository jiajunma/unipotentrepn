import CombUnipotent.AC.PositiveGrading
import CombUnipotent.AC.SpecialFibre

/-! # Pass a graded parameter to the opposite ring -/

noncomputable section
namespace BMSZ.AC.Saturation
open Module

variable {B : Type} [Ring B] {z : Parameter B}

open MulOpposite

def Parameter.opposite (z : Parameter B) : Parameter Bᵐᵒᵖ where
  t := op z.t
  central x := by
    apply unop_injective
    exact (z.central x.unop).eq.symm
  regular := by
    intro x y h
    apply unop_injective
    apply z.regular
    change z.t * x.unop = z.t * y.unop
    rw [(z.central _).eq,(z.central _).eq]
    exact congrArg unop h

/-- The special fibre stays in the original commutative ring. -/
def SpecialFibre.opposite {A : Type} [CommRing A] (p : SpecialFibre z A) :
    SpecialFibre z.opposite A where
  reduce := p.reduce.fromOpposite (fun _ _ ↦ Commute.all _ _)
  onto a := by
    obtain ⟨x,hx⟩ := p.onto a
    exact ⟨op x,hx⟩
  kernel x := by
    change (∃ y, (op z.t)^1*y = x) ↔ p.reduce x.unop = 0
    rw [← p.kernel]
    change (∃ y, (op z.t)^1*y = x) ↔ ∃ y, z.t^1*y = x.unop
    simp only [pow_one]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y.unop,(z.central y.unop).eq⟩
    rintro ⟨y,hy⟩
    refine ⟨op y,unop_injective ?_⟩
    exact (z.central y).eq.symm.trans hy

def Pieces.opposite (D : Pieces z) : Pieces z.opposite where
  part i := AddMonoidHom.mulOp (D.part i)
  split x := by
    obtain ⟨n,h⟩ := D.split x.unop
    refine ⟨n,unop_injective ?_⟩
    rw [Finset.unop_sum]
    exact h
  same i x := congrArg op (D.same i x.unop)
  other h x := congrArg op (D.other h x.unop)
  product i j a b := by
    rw [Nat.add_comm]
    exact congrArg op (D.product j i b.unop a.unop)
  parameter := congrArg op D.parameter

end BMSZ.AC.Saturation
