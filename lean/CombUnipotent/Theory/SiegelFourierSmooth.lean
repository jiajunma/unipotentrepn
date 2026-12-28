import CombUnipotent.Theory.SiegelFourierCharacter

/-! # Smooth compact characters along all continuous one-parameter subgroups -/

noncomputable section

namespace BMSZ.Theory.SiegelFourier
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open ClassicalSpace Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open OrthogonalSum
open Analysis.SectionTen.Moment.Fock.Schrodinger
open Complex (I)

variable {K : Type} [Group K] [TopologicalSpace K] (χ : K →* ℂ) (hχ : Continuous χ)

def power (m : ℤ) : K →* ℂ where
  toFun a := χ a ^ m
  map_one' := by rw [map_one,one_zpow]
  map_mul' a b := by rw [map_mul,mul_zpow]

omit [TopologicalSpace K] in
theorem nonzero (a : K) : χ a ≠ 0 := ((Group.isUnit a).map χ).ne_zero

include hχ

theorem cont (m : ℤ) : Continuous (power χ m) :=
  hχ.zpow₀ m (fun k ↦ .inl (nonzero χ k))

theorem order (n : ℕ) (c : ℂ) :
    Extension.order {d : ℝ → K | Direction d} (fun k ↦ c * χ k) n := by
  induction n generalizing c with
  | zero => exact continuous_const.mul hχ
  | succ n ih =>
    rw [Extension.order]
    refine ⟨continuous_const.mul hχ,fun d hd ↦ ?_⟩
    change Direction d at hd
    have h := (OneParam.differentiable (χ ∘ d) (hχ.comp hd.cont)
      (by rw [Function.comp_apply,hd.zero,map_one])
      (by intro x y; rw [Function.comp_apply,hd.add,map_mul]; rfl) 0).hasDerivAt
    refine ⟨_,ih (c * deriv (χ ∘ d) 0),fun k ↦ ?_⟩
    simp_rw [map_mul]
    rw [mul_right_comm,mul_assoc]
    exact (h.const_mul (χ k)).const_mul c

theorem smooth (m : ℤ) :
    (⟨_,cont χ hχ m⟩ : C(K,ℂ)) ∈ Extension.smooth {d | Direction d} := by
  intro n
  change Extension.order _ (fun k ↦ power χ m k) n
  simpa only [one_mul] using order (power χ m) (cont χ hχ m) n 1

end BMSZ.Theory.SiegelFourier
