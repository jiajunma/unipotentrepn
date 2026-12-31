import CombUnipotent.Theory.SiegelCriterionModels
import CombUnipotent.Analysis.PositiveCanonical

/-! # Schrödinger operators fixing the momentum subspace -/

noncomputable section

namespace BMSZ.Theory.SiegelDistribution
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open Heisenberg.Siegel
variable {n : ℕ} (E : Canonical n) (hb : ∀ v, E.b v = 0)

include hb in
theorem position_injective : Function.Injective E.a := by
  intro u v he
  apply dot_ext
  intro x
  have hx (v) : dot (E.d x) (E.a v) = dot x v := by simpa [hb] using E.da x v
  rw [dot_comm u,dot_comm v,← hx,← hx,he]

def position : Coord n ≃L[ℝ] Coord n :=
  (LinearEquiv.ofInjectiveEndo E.a.toLinearMap (position_injective E hb)).toContinuousLinearEquiv

theorem position_apply (x) : position E hb x = E.a x := rfl

def model := E.openLift (position E hb) (position_apply E hb)

theorem horizontal_zero (x) : E.upper (position E hb) x = 0 := by
  change (position E hb).symm (E.b x) = 0
  rw [hb,map_zero]

theorem no_horizontal (u : Model n) :
    (horizontal (E.upper (position E hb)) (E.upper_adj _ (position_apply E hb))).op u = u := by
  let H := Fourier.liftQuarter n
  let A := E.upper (position E hb)
  have he (w : Model n) : Siegel.mult A w = w := by
    ext x
    rw [Siegel.mult_apply]
    simp [Siegel.quadratic,A,horizontal_zero]
  change H.op.symm (Siegel.mult A (H.op u)) = u
  rw [he,H.op.symm_apply_apply]

theorem model_formula (u : Model n) (x : Coord n) :
    (model E hb).op u x = chi (quadratic (-E.lower (position E hb)) x) *
      (HalfDensity.scalar (position E hb) * u ((position E hb).symm x)) := by
  change Siegel.mult (-E.lower (position E hb)) (HalfDensity.op (position E hb)
    ((horizontal _ (E.upper_adj _ (position_apply E hb))).op u)) x = _
  rw [no_horizontal,Siegel.mult_apply,HalfDensity.op_apply]

theorem model_zero (u : Model n) :
    (model E hb).op u 0 = HalfDensity.scalar (position E hb) * u 0 := by
  rw [model_formula]
  simp [quadratic]

variable (T : Implementer n)

theorem scalar (h : E.Implements T) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ u, T.op u 0 = z * HalfDensity.scalar (position E hb) * u 0 := by
  obtain ⟨z,hz,he⟩ := T.projective (model E hb) h
  refine ⟨z,hz,fun u ↦ ?_⟩
  rw [he,smul_apply,smul_eq_mul,model_zero,mul_assoc]

end BMSZ.Theory.SiegelDistribution
