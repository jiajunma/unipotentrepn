import CombUnipotent.Howe.CompactFixed
import CombUnipotent.Howe.Zero

/-!
# Both parities for a phase reflection

Suppose a Schrödinger operator implements the negative identity
on phase space. It anticommutes with a momentum operator. Since
that operator does not kill the vacuum in positive dimension,
the implementer cannot be scalar.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis Analysis.Heisenberg Analysis.Symplectic
open scoped Classical

variable {n : ℕ} (T : Implementer n)

theorem momentum_nonzero (hn : 0 < n) :
    momentum (1 : Coord n) (Vacuum.vector n) ≠ 0 := by
  intro h
  have he : momentum (1 : Coord n) (Vacuum.vector n) 1 = 0 := by rw [h]; rfl
  rw [momentum_apply,Vacuum.vector_apply] at he
  have hv : (dot (1 : Coord n) 1 : ℝ) ≠ 0 := by
    simp [dot,hn.ne']
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast (Real.sqrt_pos_of_pos
    (by norm_num : (0:ℝ) < 2)).ne') Complex.I_ne_zero)
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hv)
      (Complex.ofReal_ne_zero.mpr (mul_pos (normal_pos n) (Real.exp_pos _)).ne')) he

variable (h : ∀ x z, T.sym (point x z) = point (-x) z)
include h

theorem reflect_momentum (v : Coord n) (u : Model n) :
    T.op (momentum v u) = -momentum v (T.op u) := by
  have ht (t : ℝ) : T.sym (rayPoint 0 v t) = pline (-v) t := by
    change T.sym (point (join (t • 0) (t • v)) 0) = _
    rw [h,smul_zero]
    refine Point.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) rfl
    all_goals simp [point,join,pline]
  have he := T.derived _ _ ht u (momentum_deriv (-v) _)
  have h₀ : generator 0 v u = momentum v u := by
    ext x
    change position 0 u x + momentum v u x = _
    rw [position_apply,map_zero,mul_zero,zero_add]
  rw [h₀] at he
  rw [← he]
  ext x
  change momentum (-v) (T.op u) x = -(momentum v (T.op u) x)
  simp [momentum_apply,dot,Finset.sum_neg_distrib]

theorem reflect_not_scalar (hn : 0 < n) (c : ℂ) (hc : c ≠ 0) :
    ¬ ∀ u, T.op u = c • u := by
  intro e
  have ht := reflect_momentum T h 1 (Vacuum.vector n)
  rw [e,e,map_smul] at ht
  have hz : (2 : ℂ) • (c • momentum 1 (Vacuum.vector n)) = 0 := by
    rw [two_smul,add_eq_zero_iff_eq_neg]
    exact ht
  exact smul_ne_zero two_ne_zero (smul_ne_zero hc (momentum_nonzero hn)) hz

end BMSZ.Howe.SmoothTower
