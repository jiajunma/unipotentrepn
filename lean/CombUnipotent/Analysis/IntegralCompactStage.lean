import CombUnipotent.Analysis.IntegralCompactStrong
import CombUnipotent.Analysis.IntegralTenPrincipal

/-! # The partial cycle theory on the native groups of the induction -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.PolynomialImage
open Module
open scoped Classical

open MeasureTheory MvPolynomial QuotientDual
open scoped ComplexConjugate

open _root_.ILS BMSZ.Orbit BMSZ.Orbit.MYD BMSZ.ClassicalSpace.PolarOrbit
open InductionStep Symplectic
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open

variable {S : Stage} {I : Type} [Fintype I] {P : Paths S.V S.G I}
  {Z : Associated.{0} (Poly S.V) S.native.K MarkedCycle}

def stageCycles (S : Stage) (P : Paths S.V S.G I)
    (Z : Associated.{0} (Poly S.V) S.native.K MarkedCycle) :
    InductionStep.Associated.{0} S.G :=
  strong (Layers.theory P S.dk S.native.K.subtype Z)

theorem stage_read {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    (h : S.cycles = stageCycles S P Z) (t : S.G →* (Y →L[ℂ] Y)) (v : MarkedCycle) :
    S.cycles.has t v ↔
      (∀ x, Continuous fun g ↦ t g x) ∧ Layers.Computes P S.dk S.native.K.subtype Z t v := by
  rw [h]
  rfl

def realization (h : S.cycles = stageCycles S P Z) : Characters.Realization (S := S) P Z where
  domain t := (∀ x, Continuous fun g ↦ t g x) ∧ Layers.Admits S.dk S.native.K.subtype t
  stable t χ f _ := ⟨fun x ↦ χ.cont.smul (f.1 x),
    twist_admits f.2 continuous_subtypeVal χ⟩
  read t v := by
    rw [stage_read h,Layers.Computes,and_assoc]

theorem characters (h : S.cycles = stageCycles S P Z) (hp : P.Doubles)
    (hz : OrthogonalSign S → Characters.GradedLaw (S := S) Z 1 1 ∧
      Characters.GradedLaw (S := S) Z 0 1) :
    CharacterLaw S :=
  Characters.characterLaw (realization h) hp hz

end BMSZ.Analysis.SectionTen.Moment.PolynomialImage
