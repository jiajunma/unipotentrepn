import CombUnipotent.Howe.AlgebraicPartners

/-!
# Isomorphism classes of irreducible algebraic pair modules

The representative may use any vector space in the universe of the
polynomial representation. Equivalence preserves both actions.
-/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {Y U Z' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z'] [Module ℂ Z']

structure SimpleObject (s : Cover G Q) where
  carrier : Type
  [add : AddCommGroup carrier]
  [space : Module ℂ carrier]
  rep : HC s carrier
  simple : rep.Irreducible

attribute [instance] SimpleObject.add SimpleObject.space

def algebraicSetoid (s : Cover G Q) : Setoid (SimpleObject s) where
  r A B := A.rep.Isomorphic B.rep
  iseqv := ⟨fun A ↦ HC.Isomorphic.refl A.rep,fun h ↦ h.symm,fun h k ↦ h.trans k⟩

abbrev SimpleLabel (s : Cover G Q) := Quotient (algebraicSetoid s)

def SimpleObject.tag (A : SimpleObject s) : SimpleLabel s := Quotient.mk _ A

theorem SimpleObject.tag_eq (A B : SimpleObject s) :
    A.tag = B.tag ↔ A.rep.Isomorphic B.rep :=
  ⟨fun h ↦ Quotient.exact h,fun h ↦ Quotient.sound (s := algebraicSetoid s) h⟩

namespace Model

variable (Z : Model s t α β b) (hs : ClassicalCover s) (ht : ClassicalCover t)

def partners (x : SimpleLabel s) (y : SimpleLabel t) : Prop :=
  Quotient.liftOn₂ x y (fun A B ↦ Z.Matches A.rep B.rep)
    (fun _ _ _ _ h k ↦ propext (Z.matches_iso h k))

theorem partners_tag (A : SimpleObject s) (B : SimpleObject t) :
    Z.partners A.tag B.tag ↔ Z.Matches A.rep B.rep := Iff.rfl

include hs ht

theorem unique_left {x u : SimpleLabel s} {y : SimpleLabel t}
    (h : Z.partners x y) (k : Z.partners u y) : x = u := by
  induction x using Quotient.inductionOn with
  | _ A =>
    induction u using Quotient.inductionOn with
    | _ C =>
      induction y using Quotient.inductionOn with
      | _ B =>
        exact (A.tag_eq C).mpr (Z.unique_algebraic_source hs ht A.rep B.rep C.rep
          A.simple B.simple C.simple h k)

theorem unique_right {x : SimpleLabel s} {y v : SimpleLabel t}
    (h : Z.partners x y) (k : Z.partners x v) : y = v := by
  induction x using Quotient.inductionOn with
  | _ A =>
    induction y using Quotient.inductionOn with
    | _ B =>
      induction v using Quotient.inductionOn with
      | _ C =>
        exact (B.tag_eq C).mpr (Z.unique_algebraic_target hs ht A.rep B.rep C.rep
          A.simple B.simple C.simple h k)

end Model
end BMSZ.AC
