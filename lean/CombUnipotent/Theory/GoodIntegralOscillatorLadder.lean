import CombUnipotent.Analysis.NativeAdmissible
import CombUnipotent.Analysis.NativeFirst
import CombUnipotent.Analysis.IntegralTenChain
import CombUnipotent.Analysis.HeisenbergRotation
import CombUnipotent.Analysis.IntegralFockCanonical
import CombUnipotent.Analysis.IntegralFockAdjoint

/-! # The real creation and annihilation operators in a Schrödinger chart -/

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


namespace Ladder
open Real Finset Module
open Complex (I)
open Moment.Fock
open scoped SchwartzMap
variable {n : ℕ}

/-- We use the negative of the project's creation operator, so that
it is the adjoint of the fixed annihilation operator. -/
def up (v : Coord n) := -Heisenberg.creation v

abbrev down (v : Coord n) := Heisenberg.annihilator v

theorem up_apply (v : Coord n) (u : Model n) (x : Coord n) :
    up v u x = (√2 : ℂ) * ((dot v x : ℂ) * u x - fderiv ℝ u x v) := by
  change -(creation v u x) = _
  rw [creation_apply]
  ring

def raise (u : Model n) : Coord n →ₗ[ℝ] Model n where
  toFun v := up v u
  map_add' v w := by
    ext x
    change up (v+w) u x = up v u x + up w u x
    simp only [up_apply,add_dot,Complex.ofReal_add,map_add]
    ring
  map_smul' c v := by
    ext x
    change up (c • v) u x = c • up v u x
    simp only [up_apply,smul_dot,Complex.ofReal_mul,map_smul,Complex.real_smul]
    ring

theorem raise_apply (u : Model n) (v : Coord n) : raise u v = up v u := rfl

def lower (u : Model n) : Coord n →ₗ[ℝ] Model n where
  toFun v := down v u
  map_add' v w := by
    ext x
    change down (v+w) u x = down v u x + down w u x
    simp only [down,annihilator_apply,add_dot,Complex.ofReal_add,map_add]
    ring
  map_smul' c v := by
    ext x
    change down (c • v) u x = c • down v u x
    simp only [down,annihilator_apply,smul_dot,Complex.ofReal_mul,map_smul,Complex.real_smul]
    ring

theorem lower_apply (u : Model n) (v : Coord n) : lower u v = down v u := rfl

theorem up_eq (v : Coord n) (u : Model n) : up v u = -(position v u + I • momentum v u) := rfl

theorem down_eq (v : Coord n) (u : Model n) : down v u = position v u - I • momentum v u := rfl

theorem up_down (v : Coord n) (u : Model n) :
    up v u + down v u = (-2*I) • momentum v u := by
  simp only [up_eq,down_eq]
  module

theorem down_vacuum (v : Coord n) : down v (Vacuum.vector n) = 0 := vacuum_killed v

theorem up_comm (v w : Coord n) (u : Model n) : up v (up w u) = up w (up v u) := by
  simp only [up_eq,map_neg,map_add,map_smul,
    Schrodinger.first v w,Schrodinger.mixed,Schrodinger.last v w,dot_comm v w]
  module

theorem down_comm (v w : Coord n) (u : Model n) :
    down v (down w u) = down w (down v u) := by
  simp only [down_eq,map_sub,map_smul,
    Schrodinger.first v w,Schrodinger.mixed,Schrodinger.last v w,dot_comm v w]
  module

theorem commute (v w : Coord n) (u : Model n) :
    down v (up w u) = up w (down v u) + (4 * (dot v w : ℂ)) • u := by
  simp only [up_eq,down_eq,
    map_neg,map_add,map_sub,map_smul,Schrodinger.first v w,Schrodinger.mixed,
    Schrodinger.last v w,dot_comm w v]
  have h := congrArg (· • u) Complex.I_sq
  linear_combination (norm := module) -(4 * (dot v w : ℂ)) • h

end Ladder
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
