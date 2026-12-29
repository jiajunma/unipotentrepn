import CombUnipotent.Howe.DualEquivalence
import CombUnipotent.Analysis.NativeBar

/-!
# The given unitary form in the prescribed smooth dual

Unitarizability supplies the smooth conjugate. For each fixed form
there is a continuous antilinear bijection into any prescribed dual
which realizes the form, including for a reducible source.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.InducedUnitary MeasureTheory QuotientDual
open scoped Classical
attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

namespace Contragredient

open BMSZ.Analysis.Positive SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Theory.WavefrontRow.Incidence

variable {A : ClassicalGroup} {d : A.CoverData} {X U : Action A.G}
  {J : Pairing X.V U.V} (a : Contragredient d (operators X) (operators U) J)
  {F : Form X.V} (h : UnitaryForm (fun g ↦ operators X g) F)

def conjugateRep (c : CasselmanWallach d (operators X)) : Action A.G := by
  have := c.conjugate.separated
  have := c.conjugate.poly
  exact Germs.action (conjugateAction (operators X))

theorem bar_paired (c : CasselmanWallach d (operators X))
    (h : UnitaryForm (fun g ↦ operators X g) F) :
    Contragredient d (operators X) (operators (conjugateRep c))
      (show Pairing X.V (conjugateRep c).V from conjugatePair F) :=
  c.unitary_dual h

def barEquiv (a : Contragredient d (operators X) (operators U) J)
    (h : UnitaryForm (fun g ↦ operators X g) F) : Bar X.V ≃L[ℂ] U.V :=
  (bar_paired a.left h).dualEquiv a

theorem barEquiv_pair (x : X.V) (y : Bar X.V) :
    J x (a.barEquiv h y) = F (Bar.ofBar y) x :=
  (bar_paired a.left h).changeDual_pair a x y

theorem barEquiv_action (g : A.G) (y : Bar X.V) :
    a.barEquiv h (conjugateAction (operators X) g y) = U.act g (a.barEquiv h y) :=
  (bar_paired a.left h).dualEquiv_intertwines a g y

def realizeForm (a : Contragredient d (operators X) (operators U) J)
    (h : UnitaryForm (fun g ↦ operators X g) F) : X.V →L⋆[ℂ] U.V :=
  (a.barEquiv h).toContinuousLinearMap.comp Bar.toBar

theorem realizeForm_value (x y : X.V) : J x (a.realizeForm h y) = F y x :=
  a.barEquiv_pair h x (Bar.toBar y)

theorem realizeForm_bijective : Function.Bijective (a.realizeForm h) := by
  refine ⟨fun x y e ↦ ?_,fun u ↦ ?_⟩
  · have he : Bar.toBar x = Bar.toBar y := (a.barEquiv h).injective e
    exact congrArg Bar.ofBar he
  · obtain ⟨v,rfl⟩ := (a.barEquiv h).surjective u
    exact ⟨Bar.ofBar v,rfl⟩

include a h in
theorem conjugate_order_iff (μ : ℝ) :
    Bounded A.native.geometry A.sig.kind.mult μ A.native.profile (operators X) J ↔
    Bounded A.native.geometry A.sig.kind.mult μ A.native.profile (operators X) (conjugatePair F) :=
  a.order_iff (bar_paired a.left h) μ

end Contragredient
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
