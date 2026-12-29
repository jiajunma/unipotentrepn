import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Ring

/-! # Half weights and the finite trace identity -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open scoped Real

theorem negative_half_return :
    Complex.exp ((((2 * π : ℝ) : ℂ)) * -(Complex.I * (-(1 / 2)))) = -1 := by
  have h : ((((2 * π : ℝ) : ℂ)) * -(Complex.I * (-(1 / 2)))) = (π : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_pi_mul_I

theorem left_factor_bijective {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (E F : Module.End ℂ V) (h : Function.Injective (E * F)) :
    Function.Bijective E := by
  have hEFsurj : Function.Surjective (E * F) := LinearMap.surjective_of_injective h
  have hEsurj : Function.Surjective E := by
    intro y
    obtain ⟨x, hx⟩ := hEFsurj y
    refine ⟨F x, ?_⟩
    simpa using hx
  exact ⟨(LinearMap.injective_iff_surjective).mpr hEsurj, hEsurj⟩

end BMSZ.Theory.Paper.JAMS.Minimal
