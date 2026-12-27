import CombUnipotent.Unitary.Read
import CombUnipotent.Orbit.UnitaryMatch

/-! # Matching the definite parts of two Hermitian forms -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : Hermitian V} {R : Hermitian W} {T : Module.End ℂ V} {N : Module.End ℂ W}

namespace Isometry
open Hermitian
variable {P : Submodule ℂ V} {U : Submodule ℂ W} {δ : ℝ}

@[instance_reducible] def core (h : Q.Definite δ P) (hd : δ ≠ 0) :
    InnerProductSpace.Core ℂ P where
  inner x y := (δ : ℂ) * Q.B y x
  conj_inner_symm x y := by simp [Q.herm]
  re_inner_nonneg x := by
    change 0 ≤ ((δ : ℂ) * Q.B x x).re
    rw [Complex.re_ofReal_mul]
    exact h.nonneg x.property
  add_left x y z := by simp [Q.add_right,mul_add]
  smul_left x y r := by simp [Q.smul_right,mul_left_comm]
  definite x he := by
    change (δ : ℂ) * Q.B x x = 0 at he
    exact Subtype.ext (h.ne x.property ((mul_eq_zero.mp he).resolve_left
      (Complex.ofReal_ne_zero.mpr hd)))

theorem definite [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (h : Q.Definite δ P) (k : R.Definite δ U) (hd : δ ≠ 0)
    (he : finrank ℂ P = finrank ℂ U) :
    ∃ e : P ≃ₗ[ℂ] U, ∀ x y : P, R.B (e x) (e y) = Q.B x y := by
  let : NormedAddCommGroup P := (core h hd).toNormedAddCommGroup
  let : NormedAddCommGroup U := (core k hd).toNormedAddCommGroup
  let : InnerProductSpace ℂ P := InnerProductSpace.ofCore (core h hd).toCore
  let : InnerProductSpace ℂ U := InnerProductSpace.ofCore (core k hd).toCore
  let e := (stdOrthonormalBasis ℂ P).equiv (stdOrthonormalBasis ℂ U) (finCongr he)
  exact ⟨e.toLinearEquiv,fun x y ↦ mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hd)
    (e.inner_map_map y x)⟩

end Isometry

end BMSZ.TypeA.Induction
