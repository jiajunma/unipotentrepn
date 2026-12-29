import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Ring

/-! # Half weights and the finite trace identity -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open scoped Real

theorem half_integrating_factor (f : ℝ → ℂ) (a : ℂ) (t : ℝ) (h : HasDerivAt f (a * f t) t) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * -a) * f s) 0 t := by
  convert (((hasDerivAt_id' t).ofReal_comp.mul_const (-a)).cexp).mul h using 1
  simp only [Complex.ofReal_one, one_mul]
  ring

theorem return_zero (f : ℝ → ℂ) (a : ℂ) (T : ℝ) (he : Complex.exp ((T : ℂ) * -a) = -1)
    (hp : f T = f 0)
    (h : Complex.exp ((T : ℂ) * -a) * f T = Complex.exp (((0 : ℝ) : ℂ) * -a) * f 0) :
    f 0 = 0 := by
  rw [he, hp] at h
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, neg_one_mul] at h
  have hz : (2 : ℂ) * f 0 = 0 := by
    rw [two_mul]
    exact neg_eq_iff_add_eq_zero.mp h
  exact (mul_eq_zero.mp hz).resolve_left two_ne_zero

theorem injective_product {V : Type} [AddCommGroup V] [Module ℂ V] (E F A B : Module.End ℂ V)
    (h : E * F = A * B) (ha : Function.Injective A) (hb : Function.Injective B) :
    Function.Injective (E * F) := by
  rw [h]
  exact ha.comp hb

theorem conjugate_translation {V : Type} [AddCommGroup V] [Module ℂ V] (A : Module.End ℂ V)
    (e : V ≃ₗ[ℂ] V) (h : ∀ x, A (e x) - e (A x) = e x) :
    e.conj (A + 1) = A := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
  change e (A x + x) = A (e x)
  rw [map_add]
  exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp (h x)).symm

theorem trace_translation_absurd {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (A : Module.End ℂ V) (e : V ≃ₗ[ℂ] V)
    (h : e.conj (A + 1) = A) :
    False := by
  have ht := LinearMap.trace_conj' (A + 1) e
  rw [h, map_add, LinearMap.trace_one] at ht
  have hz : (Module.finrank ℂ V : ℂ) = 0 :=
    add_left_cancel (ht.symm.trans (add_zero _).symm)
  exact (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) (M := V)).ne') hz

end BMSZ.Theory.Paper.JAMS.Minimal
