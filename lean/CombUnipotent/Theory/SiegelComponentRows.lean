import CombUnipotent.Theory.SiegelComponentSupport
import CombUnipotent.Theory.SiegelComponentRank

/-! # Canonical components in both orthogonal rows -/

noncomputable section

namespace BMSZ.Theory.SiegelComponent
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

open Orbit Orbit.SYD
variable (P : SiegelProblem) (hs : P.s = .C ∨ P.s = .M)
include hs

def split : Components (SiegelResidual.factor P.factors) (determinant P.R) :=
  components (P.factors.normalized _) (continuous P hs) (interchange P hs)

theorem first_support (v : (SiegelResidual.factor P.factors).X) :
    v ∈ (split P hs).primary ↔ ∀ a, determinant P.R a = -1 →
      (P.factors.normalized (SiegelFactors.first P.s)).compact v a = 0 :=
  support _ _ _ _

theorem translation (v : (SiegelResidual.factor P.factors).X) :
    (split P hs).swap v = (SiegelResidual.factor P.factors).τ (grading P.R).val v := rfl

def Data : Prop :=
  ∃ A : Operators (split P hs) false, Nonempty (SiegelCasimir.Compact A (P.xs.sum/2))

theorem casimir (h : Data P hs) : SiegelCasimir.Data P := Or.inl ⟨hs,split P hs,h⟩

theorem transitions (h : Data P hs) : SiegelSteps.Transitions P :=
  SiegelCasimir.transitions P (casimir P hs h)

theorem bounds (h : Data P hs) : SiegelLength.Bounds P :=
  SiegelCasimir.bounds P (casimir P hs h)

end BMSZ.Theory.SiegelComponent
