import CombUnipotent.Howe.OneSpace

/-!
# The square of a momentum operator has no eigenvectors

On the Schwartz model its eigenvalue would force a nonconstant
quadratic polynomial to be constant on a nonempty open set.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.Heisenberg Filter Topology
open scoped Classical

variable {n : ℕ}

def squareMomentum : Module.End ℂ (Model n) :=
  (momentum (1 : Coord n)).toLinearMap.comp (momentum (1 : Coord n)).toLinearMap

theorem square_level {c : ℂ} {u : Model n} (h : squareMomentum u = c • u)
    {x y : Coord n} (hx : u x ≠ 0) (hy : u y ≠ 0) :
    (dot 1 x)^2 = (dot 1 y)^2 := by
  let a := (Real.sqrt 2 : ℂ) * Complex.I
  have hn : a ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos_of_pos (by norm_num)).ne') Complex.I_ne_zero
  have eq (z : Coord n) (hz : u z ≠ 0) : a^2 * (dot 1 z : ℂ)^2 = c := by
    apply mul_right_cancel₀ hz
    have e : momentum 1 (momentum 1 u) z = c * u z := by
      change squareMomentum u z = (c • u) z
      rw [h]
    rw [momentum_apply,momentum_apply] at e
    rw [← e]
    dsimp [a]
    ring
  exact_mod_cast mul_left_cancel₀ (pow_ne_zero 2 hn) ((eq x hx).trans (eq y hy).symm)

theorem momentum_no_eigen (hn : 0 < n) {c : ℂ} {u : Model n}
    (h : squareMomentum u = c • u) : u = 0 := by
  ext x
  change u x = 0
  by_contra hne
  have ha : ∀ᶠ t : ℝ in 𝓝 0, u (x + t • (1 : Coord n)) ≠ 0 := by
    have g : Continuous fun t : ℝ ↦ u (x + t • (1 : Coord n)) :=
      u.continuous.comp (by fun_prop)
    exact g.continuousAt.eventually_ne (by simpa using hne)
  have hb : ∀ᶠ t : ℝ in 𝓝 0, u (x + (-t) • (1 : Coord n)) ≠ 0 :=
    (show Tendsto Neg.neg (𝓝 (0 : ℝ)) (𝓝 0) by simpa using
      (continuous_neg.tendsto (0 : ℝ))).eventually ha
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hp,hm⟩ := (pos.and ((ha.and hb).filter_mono nhdsWithin_le_nhds)).exists
  have e := square_level h hne hp
  have f := square_level h hne hm
  rw [dot_add,dot_smul] at e f
  have hv : dot (1 : Coord n) 1 ≠ 0 := by simp [dot,hn.ne']
  have hpos := sq_pos_of_ne_zero (mul_ne_zero ht.ne' hv)
  nlinarith

end BMSZ.Theory.Paper.Howe
