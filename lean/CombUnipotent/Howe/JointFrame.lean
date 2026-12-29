import CombUnipotent.Howe.JointActual
import CombUnipotent.Howe.WeylFrame

/-!
# Normalized joint coefficients on a given smooth row

Use the vacuum lines of a placed doubled family. The real
operator comparisons apply to the same frame that differentiates
the two factors in the integral lift.
-/

noncomputable section
namespace BMSZ.Howe.JointTest
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.Symplectic
open Theory Theory.GoodOscillator Theory.Paper.Howe CenterTransfer
open Analysis.SectionTen.Moment.Fock
attribute [local instance] Two.model_poly Theory.GoodOscillator.separates

variable {S A : Stage} {x : ℕ} {X : Smooth A} {T : Theta S X x}
    (r : RowFrame T) {v : ModelAt S} {v' : ModelAt A}
    (H : v.HarishChandra S.center) (H' : v'.HarishChandra A.center)

theorem frame_tests
    (hn : ∃ (m : S.toClassicalGroup.CoverData) (n : A.toClassicalGroup.CoverData),
      Two.Normalized T.Ω m.standard.line n.standard.line)
    (a : NormalizedChart H) (b : NormalizedChart H') :
    CenterTransfer.Tests H H' r.w r.w' := by
  obtain ⟨m,n,h⟩ := hn
  let P : SchrödingerPair S.toClassicalGroup A.toClassicalGroup :=
    ⟨m,n,T.descent.dual,T.l,T.Ω,T.pair,h⟩
  have he : r.w = v.action (weak_left P) := r.left.unique (v.compatible (weak_left P) S.add)
  have he' : r.w' = v'.action (weak_right P) :=
    r.right.unique (v'.compatible (weak_right P) A.add)
  rw [he,he']
  exact actual_tests H H' P T.descent.delete.rank a b

theorem frame_transfer
    (hn : ∃ (m : S.toClassicalGroup.CoverData) (n : A.toClassicalGroup.CoverData),
      Two.Normalized T.Ω m.standard.line n.standard.line)
    (a : NormalizedChart H) (b : NormalizedChart H')
    (hc : Set.range S.center.incl = (realInvariants v : Set S.R))
    (hc' : Set.range A.center.incl = (realInvariants v' : Set A.R)) :
    r.Transfer :=
  CenterTransfer.Tests.row (r := r) (frame_tests r H H' hn a b)
    (frame_lifts r v v' hn hc hc').1

end BMSZ.Howe.JointTest
