import CombUnipotent.Theory.GoodIntegralOscillatorPositive
import CombUnipotent.Theory.SiegelVacuumComparison

/-! # The reversed tensor pairing and the Hermitian normalization in (7.7) -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

variable {S R : ClassicalGroup} {n : ℕ} {Ω : Oscillator (R.G × S.G) n}

open RootDensity ActualMargins

variable {A U : ClassicalGroup} {l m k κ : ℕ}
  (d : ClassicalGroup.Diagram S A U R l m n) (ha : Two.Appears S.sig A.sig U.sig k κ)
  (ph : d.Phases)

open Heisenberg.TensorIdentification
attribute [local instance] dk_inv inv

namespace Average

namespace Reverse

attribute [local instance] CompletedTensor.polynormable

variable {X : Product l m ≃L[ℂ] Model n}
  {P : Pairing (Product l m) (Product l m)}
  (T : Ambient (move X d.ambient d.j) P S.dg)

theorem dense : DenseRange (flip (l := l) (m := m)) :=
  Function.Surjective.denseRange fun x ↦ ⟨flip x,TensorIdentification.flip_flip x⟩

include T

theorem same (x y : Product l m) :
    P y (flip x) = form d ha (X x) (X y) := by
  rw [SiegelVacuum.same_form d ha T,formula]
  change SiegelVacuum.average d ha (X y) (bar (X (flip (flip x)))) = _
  rw [TensorIdentification.flip_flip]

variable (h : UnitaryForm (fun g ↦ residual d.ambient g) (haar d ha))
include h

theorem positive (x : Product l m) : Nonnegative (realize P flip x x) := by
  rw [realize_apply,same d ha T,← haar_mk]
  let u := proj (Symplectic.source d.ambient) (X x)
  refine ⟨?_,congrArg Complex.im (Complex.conj_eq_iff_re.mp (h.hermitian u u)).symm⟩
  by_cases hz : u = 0
  · change 0 ≤ (haar d ha u u).re
    simp [hz]
  exact (h.positive u hz).le

def metric : Positive.Form (Product l m ⧸ P.ker) :=
  onBilinearQuotient T.cont dense (positive d ha T h)

theorem metric_mk (x y : Product l m) :
    metric d ha T h (P.ker.mkQ x) (P.ker.mkQ y) = P y (flip x) := rfl

theorem isometry (x y : Model n) :
    metric d ha T h (Symplectic.Rallis.projection P X x)
      (Symplectic.Rallis.projection P X y) =
    haar d ha (proj (Symplectic.source d.ambient) x) (proj (Symplectic.source d.ambient) y) := by
  change P (X.symm y) (flip (X.symm x)) = _
  rw [same d ha T,ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply,haar_mk]

theorem unitary : UnitaryForm (fun g ↦ T.left g) (metric d ha T h) := by
  refine unitary_on_bilinear T.cont dense (positive d ha T h)
    (fun g ↦ (move X d.ambient d.j).left g) _ ?_ T.left_mk
  intro g x y
  rw [same d ha T,same d ha T]
  simp only [move,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  exact invariant d ha g _ _

end Reverse
end Average
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
