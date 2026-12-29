import CombUnipotent.Orbit.Intertwining
import CombUnipotent.Orbit.GradingCartan
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Choosing an auxiliary metric in Counting §6.1

A real or quaternionic structure on a complex vector space does not come
with a metric. Average a coordinate metric with its transform by J. This
allows the spectral sign construction for the original pair of forms.
-/

noncomputable section

namespace BMSZ.Counting.Standard
open BMSZ.Orbit Module
open scoped InnerProductSpace ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] {q : Bool}
  {J : V →ₗ⋆[ℂ] V}

/-- The second term reverses the variables since J is conjugate-linear. -/
@[instance_reducible] def averageCore (e : V ≃ₗ[ℂ] W) (J : V →ₗ⋆[ℂ] V) :
    InnerProductSpace.Core ℂ V where
  inner x y := ⟪e x, e y⟫_ℂ + ⟪e (J y), e (J x)⟫_ℂ
  conj_inner_symm x y := by rw [map_add, inner_conj_symm, inner_conj_symm]
  re_inner_nonneg x := by
    rw [map_add]
    exact add_nonneg inner_self_nonneg inner_self_nonneg
  add_left x y z := by
    simp only [map_add, inner_add_left, inner_add_right, add_add_add_comm]
  smul_left x y r := by
    simp only [map_smul, map_smulₛₗ, inner_smul_left, inner_smul_right, mul_add]
  definite x hx := by
    change ⟪e x, e x⟫_ℂ + ⟪e (J x), e (J x)⟫_ℂ = 0 at hx
    by_contra hn
    have hp := (re_inner_self_pos (𝕜 := ℂ) (x := e x)).mpr (by simpa using hn)
    have ht := add_pos_of_pos_of_nonneg hp
      (inner_self_nonneg (𝕜 := ℂ) (x := e (J x)))
    rw [← map_add, hx, map_zero] at ht
    exact ht.false

theorem average_anti (e : V ≃ₗ[ℂ] W) (hj : JSquare q J) (x y : V) :
    (averageCore e J).inner (J x) (J y) = conj ((averageCore e J).inner x y) := by
  change ⟪e (J x), e (J y)⟫_ℂ + ⟪e (J (J y)), e (J (J x))⟫_ℂ =
    conj (⟪e x, e y⟫_ℂ + ⟪e (J y), e (J x)⟫_ℂ)
  rw [hj, hj, map_smul, map_smul, inner_smul_left, inner_smul_right,
    jsign_conj, ← mul_assoc, jsign_sq, one_mul, map_add, inner_conj_symm, inner_conj_symm,
    add_comm]

/-- Produce a compatible grading without including a positive metric among
the hypotheses on a standard representation. -/
theorem polar [FiniteDimensional ℂ V] {Q : Hermitian V} {d : ℂ}
    (hj : JSquare q J) (hn : ∀ x, (∀ y, Q.B x y = 0) → x = 0)
    (hd : d = 1 ∨ d = -1) (hq : ∀ x y, Q.B (J x) (J y) = d * conj (Q.B x y)) :
    Nonempty (Hermitian.Grading Q J d) := by
  let e : V ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ V)) :=
    LinearEquiv.ofFinrankEq _ _ (by simp)
  let : NormedAddCommGroup V := (averageCore e J).toNormedAddCommGroup
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore (averageCore e J).toCore
  exact Hermitian.grading_exists hn hd hj.surjective (average_anti e hj) hq

end BMSZ.Counting.Standard
