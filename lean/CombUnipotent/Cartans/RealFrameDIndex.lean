import CombUnipotent.Cartans.RealFrameRestriction
import CombUnipotent.Cartans.RealParameterDLift

/-! # The physical type D index set from orbits of actual character families -/

noncomputable section

namespace BMSZ.Counting.CartanD.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Cartans Orbit Symbols Continuation
open CartanB.Langlands (Axis N)
variable {t s r n : ℕ} {A B G : Type} [Fintype A] [Fintype B] [Fintype G]

abbrev ParameterOrbits (e : B ⊕ G ≃ Merged t s r A) (o : Axis t s r A ≃ Fin n) :=
  MulAction.orbitRel.Quotient (Wreath.joint B G) (Classes e o)

def onOrbits (e : B ⊕ G ≃ Merged t s r A) (o : Axis t s r A ≃ Fin n) :
    MulAction.orbitRel.Quotient (Wreath.joint B G) (Point s r e) ≃ ParameterOrbits e o := by
  refine Quotient.congr (onPoints e o) ?_
  intro x y
  apply exists_congr
  intro u
  change u.val • y = x ↔ u.val • onPoints e o y = onPoints e o x
  rw [← onPoints_action,(onPoints e o).injective.eq_iff]

def chamber (e : B ⊕ G ≃ Merged t s r A) :=
  (order e).symm.trans (Fintype.equivFin _)

variable {xs : DualPart} {p q : ℕ} {K : Type} [Group K]
  (D : K ≃* integralPair xs .D) (e : OrdersD xs p q)

abbrev All (e : OrdersD xs p q) := Σ x : Shape p q, ParameterOrbits (e x) (chamber (e x))

section
variable {W X : Type} [Group W] [MulAction W X] (J : Subgroup W) {x y : X}

def changeBase (h : x = y) :
    BiOrbit.Quotient J (MulAction.stabilizer W x) ≃
    BiOrbit.Quotient J (MulAction.stabilizer W y) := by
  subst y
  exact Equiv.refl _

theorem changeBase_out (h : x = y) (z : BiOrbit.Quotient J (MulAction.stabilizer W x)) :
    (changeBase J h z).out = z.out := by
  subst y
  rfl
end

theorem point_out (z : CartanD.All e) : (rep z).point = z.2.out := Quotient.out_eq _

def regroup : (orbitTable D e).C ≃
    Σ x : Shape p q, Restriction.Cuts (crossD xs) (Point x.s x.r (e x)) where
  toFun z := ⟨z.1.1,z.1.2,changeBase (crossD xs) (point_out e z.1) z.2⟩
  invFun z := ⟨⟨z.1,z.2.1⟩,(changeBase (crossD xs) (point_out e ⟨z.1,z.2.1⟩)).symm z.2.2⟩
  left_inv z := congrArg (Sigma.mk z.1) (symm_apply_apply _ _)
  right_inv z := congrArg (Sigma.mk z.1) (congrArg (Sigma.mk z.2.1) (apply_symm_apply _ _))

def enumerate : (orbitTable D e).C ≃ All e :=
  (regroup D e).trans (sigmaCongrRight fun x ↦
    (Restriction.orbits (crossD xs) _).trans (onOrbits (e x) (chamber (e x))))

theorem chosen (z : (orbitTable D e).C) :
    ∃ u : crossD xs, u.val • point ((enumerate D e z).2.out.out) =
      onPoints (e z.1.1) (chamber (e z.1.1)) (physicalPoint D e z.1 z.2) := by
  let E := onPoints (e z.1.1) (chamber (e z.1.1))
  let a : CartanSp.Cross _ _ := z.2.out
  let y := (enumerate D e z).2
  have hy : point y.out.out = y.out := Quotient.out_eq _
  have hx : (rep z.1).point = z.1.2.out := Quotient.out_eq _
  have h : (Quotient.mk _ (E (a • (rep z.1).point)) : ParameterOrbits _ _) =
      Quotient.mk _ (point y.out.out) := by
    rw [hx,hy]
    refine Eq.trans ?_ (Quotient.out_eq y).symm
    let b := changeBase (crossD xs) (point_out e z.1) z.2
    change _ = Quotient.mk _ (E (b.out • z.1.2.out))
    rw [show b.out = a from changeBase_out _ _ _]
  exact Quotient.eq.mp h

end BMSZ.Counting.CartanD.Langlands
