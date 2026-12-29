import CombUnipotent.Howe.IntegralStrict

/-!
# Smooth adjoints for unitarizable Casselman–Wallach representations

Transpose in the smooth conjugates. This constructs an adjoint on
the original smooth spaces without assuming a bounded extension to
the Hilbert completions.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.InducedUnitary MeasureTheory QuotientDual
open scoped Classical
attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

namespace Contragredient

open BMSZ.Analysis.Positive SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Theory.WavefrontRow.Incidence

variable {A : ClassicalGroup} {d : A.CoverData} {X Y U V : Action A.G}
  (c : CasselmanWallach d (operators X)) (e : CasselmanWallach d (operators Y))
  {H : Form X.V} {K : Form Y.V}
  (u : UnitaryForm (fun g ↦ operators X g) H) (v : UnitaryForm (fun g ↦ operators Y g) K)
  (f : X.V →L[ℂ] Y.V) (hf : X.Intertwines Y f)

def adjoint : Y.V →L[ℂ] X.V :=
  Bar.ofBar.comp (((bar_paired c u).transpose (bar_paired e v) f hf).comp Bar.toBar)

theorem adjoint_pair (y : Y.V) (x : X.V) : H (adjoint c e u v f hf y) x = K y (f x) :=
  (bar_paired c u).transpose_pair (bar_paired e v) f hf x (Bar.toBar y)

theorem adjoint_intertwines : Y.Intertwines X (adjoint c e u v f hf) := by
  intro g y
  exact congrArg Bar.ofBar
    ((bar_paired c u).transpose_intertwines (bar_paired e v) f hf g (Bar.toBar y))

include c u in
theorem form_separates {x y : X.V} (h : ∀ z, H x z = H y z) : x = y :=
  congrArg Bar.ofBar (dual_separates (U := conjugateRep c) (u := Bar.toBar x)
    (v := Bar.toBar y) h (bar_paired c u))

theorem adjoint_unique (g : Y.V →L[ℂ] X.V) (h : ∀ y x, H (g y) x = K y (f x)) :
    g = adjoint c e u v f hf := by
  ext y
  exact form_separates c u fun x ↦ (h y x).trans (adjoint_pair c e u v f hf y x).symm

theorem adjoint_twice :
    adjoint e c v u (adjoint c e u v f hf) (adjoint_intertwines c e u v f hf) = f := by
  symm
  apply adjoint_unique
  intro x y
  rw [← v.hermitian,← u.hermitian,adjoint_pair]

theorem adjoint_left_inverse (h : ∀ x y, K (f x) (f y) = H x y) :
    Function.LeftInverse (adjoint c e u v f hf) f := by
  intro x
  exact form_separates c u fun y ↦ (adjoint_pair c e u v f hf (f x) y).trans (h x y)

variable {J : Pairing X.V U.V} {B : Pairing Y.V V.V}
  (a : Contragredient d (operators X) (operators U) J)
  (b : Contragredient d (operators Y) (operators V) B)

theorem transpose_realize (y : Y.V) :
    a.transpose b f hf (b.realizeForm v y) =
      a.realizeForm u (adjoint a.left b.left u v f hf y) := by
  refine dual_separates (fun x ↦ ?_) a
  rw [transpose_pair,realizeForm_value,realizeForm_value,adjoint_pair]

end Contragredient
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
