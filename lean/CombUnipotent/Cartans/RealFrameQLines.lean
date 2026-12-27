import CombUnipotent.Cartans.RealFrameQCanonical

/-! # The actual marked rows agree with the C* and D* inducing characters -/

noncomputable section

namespace BMSZ.Counting.CartanQ
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module RealMatrix Regular Standard
open Cartans Diagonal
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {p q n t s r u : ℕ}
  {U U' : Subgroup (V ≃ₗ[ℂ] V)} {G : Type} [Fintype G]

open Langlands

namespace CShape
variable (d : InC C p q) (x : CShape u G p q)

def actual : Entry (CartanSp.Cross (Letters u) G) :=
  (x.origin d).entry (x.start d) x.physical.into (signC x.s x.r) signC_sq

theorem actual_eq : actual d x = Entry.finite CShape.line CShape.square x :=
  (x.origin d).entry_eq (x.start d) (signC x.s x.r) signC_sq CShape.line CShape.square x
    x.physical

end CShape

namespace DShape
variable (d : InD C (2*u+Fintype.card G)) (x : DShape u G)

def actual : Entry (Wreath.joint (Letters u) G) :=
  (x.origin d).entry (x.start d) x.physical.into (ordinary true) (ordinary_sq true)

theorem actual_eq : actual d x = Entry.finite DShape.line DShape.square x :=
  (x.origin d).entry_eq (x.start d) (ordinary true) (ordinary_sq true) DShape.line DShape.square x
    x.physical

end DShape

end BMSZ.Counting.CartanQ
