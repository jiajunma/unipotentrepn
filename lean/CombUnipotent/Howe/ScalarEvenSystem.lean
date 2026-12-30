import CombUnipotent.Howe.ScalarEvenRows
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Simultaneous solution of the relations between the coordinate words -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar.Orthogonal
open scoped Classical Matrix

/-- A family in a complex vector space vanishes if it satisfies the doubled
relations with odd diagonal. The maps indexing the off-diagonal terms need
not be injective. -/
theorem vanish {W I V : Type} [Fintype W] [DecidableEq W]
    [AddCommGroup V] [Module ℂ V]
    (d : ℕ) (U : Finset I) (σ : I → W → W) (v : W → V)
    (h : ∀ x, (2*(d:ℂ)-1) • v x + (2:ℂ) • ∑ t ∈ U, v (σ t x) = 0) (x : W) :
    v x = 0 := by
  let B := Matrix.of fun x y : W ↦
    (if x = y then 2*(d:ℤ)-1 else 0) + 2 * ∑ t ∈ U, if σ t x = y then (1:ℤ) else 0
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro f
  have he : (B.map fun z ↦ (z : ℂ)) *ᵥ (f ∘ v) = 0 := by
    funext y
    rw [show (B.map fun z ↦ (z : ℂ)).mulVec (f ∘ v) y = _ from
      row_complex d U σ (f ∘ v) y]
    simpa only [map_add,map_smul,map_sum,smul_eq_mul,map_zero,Function.comp_apply,
      Pi.zero_apply] using congrArg f (h y)
  exact congrFun (mod_two_kernel B (row_mod_two d U σ) _ he) x

/-- The same simultaneous argument in the quotient by a subspace, allowing
arbitrary linear relations among the original vectors. -/
theorem in_subspace {W I V : Type} [Fintype W] [DecidableEq W]
    [AddCommGroup V] [Module ℂ V]
    (d : ℕ) (U : Finset I) (σ : I → W → W) (v : W → V) (M : Submodule ℂ V)
    (h : ∀ x, (2*(d:ℂ)-1) • v x + (2:ℂ) • ∑ t ∈ U, v (σ t x) ∈ M) (x : W) :
    v x ∈ M := by
  apply (Submodule.Quotient.mk_eq_zero M).mp
  refine vanish d U σ (M.mkQ ∘ v) ?_ x
  intro y
  have hy : M.mkQ _ = 0 := (Submodule.Quotient.mk_eq_zero M).mpr (h y)
  simpa only [map_add,map_smul,map_sum,Function.comp_apply] using hy

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar.Orthogonal
