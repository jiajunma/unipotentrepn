import CombUnipotent.Theory.MixedParameterGenuineSections

/-! # The two determinant characters on the geometric flag -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Flag
open Topology MeasureTheory
variable {T : Tower} {C : Charts T} {s : Kind} {z : Signs} {S : Stage}
  (u : Position C S s z)

def det : T.G s z →* ℂ := (FinalTwist.determinant S).val.comp u.group.symm.toMonoidHom

theorem det_val (a : T.G s z) : det u a = (projection u a).val.toLinearMap.det := rfl

theorem det_continuous : Continuous (fun a : Domain u ↦ det u a) :=
  (FinalTwist.determinant S).cont.comp (chart_embedding u).continuous

def defining : T.G s z →* (S.V ≃ₗ[ℂ] S.V) := S.space.realGroup.subtype.comp (projection u)

end Flag

namespace Flag
open Module LinearMap ClassicalSpace
variable {T : Tower} {C : Charts T} {s : Kind} {z w : Signs} {S R : Stage}
  {P : Submodule ℂ S.V} (hp : Isotropic S.space P) {q : Bool} {b : DualPart}
  (u : Position C S s z) (v : Position C R s w)
  (o : hp.adapted.space.gradingSignature = R.signs)
  (e : q = quaternionic S.sig.kind) (n : finrank ℂ P = b.sum)
  (d : R.toClassicalGroup.CoverData) (hs : s ≠ .M)

def flagAction : SmoothInduction.FlagAction (parabolic u P)
    (fun a ↦ (plainLevi hp u v o e n d hs a).2) (det u) (det v) where
  V := S.V
  C := S.space
  P := P
  null := hp.null
  g := defining u
  iso a := (projection u a).property.1
  stable a := stable (projected u P a)
  W := R.V
  r := defining v
  e := quotientBasis hp (u.kind.trans v.kind.symm) o
  middle a x := by
    change _ = (projection v (plainLevi hp u v o e n d hs a).2).val _
    rw [plain_residual]
    exact quotient_action hp (projected u P a) (u.kind.trans v.kind.symm) o x
  det := det_val u
  det' := det_val v

end Flag

end BMSZ.Theory.MixedParameter
