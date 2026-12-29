import CombUnipotent.Annihilator.Auxiliary
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Homogeneous polynomials and interpolation along a line

Work with polynomial functions on the actual Cartan space. The argument
with a separating functional applies also to an infinite dimensional
target. No assumption of density in central directions is needed.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Powers
open Module Polynomial
open scoped Classical Pointwise

section Line
variable {R : Type} [CommRing R] [Algebra ℂ R] (V : Submodule ℂ R)

theorem line_polynomial (x y : R) (d : ℕ) (f : Dual ℂ R) :
    ∃ p : ℂ[X], ∀ a : ℂ, p.eval a = f ((x + a • y)^d) := by
  let z := fun i ↦ y ^ i * x ^ (d-i) * (d.choose i : R)
  refine ⟨∑ i ∈ Finset.range (d+1), C (f (z i)) * X^i,fun a ↦ ?_⟩
  rw [add_comm x,add_pow,eval_finsetSum,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval_mul,eval_C,eval_pow,eval_X,smul_pow,smul_mul_assoc,smul_mul_assoc,
    map_smul,smul_eq_mul,mul_comm]

/-- Extrapolate from all nonnegative integers to the whole line. -/
theorem line {x y : R} {d : ℕ} (h : ∀ n : ℕ, (x + n • y)^d ∈ V) (a : ℂ) :
    (x + a • y)^d ∈ V := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V _).mp
  intro f hf
  obtain ⟨p,hp⟩ := line_polynomial x y d f
  have e : p = 0 := by
    apply p.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
    rintro _ ⟨n,rfl⟩
    change p.eval (n : ℂ) = eval (n : ℂ) 0
    rw [hp,Nat.cast_smul_eq_nsmul,eval_zero]
    exact (V.mem_dualAnnihilator _).mp hf _ (h n)
  rw [← hp,e,eval_zero]

/-- The direction itself belongs to the span, by homogeneity. -/
theorem direction {x y : R} {d : ℕ} (h : ∀ n : ℕ, (x + n • y)^d ∈ V) : y^d ∈ V := by
  have hh (n : ℕ) : (y+x+n • x)^d ∈ V := by
    let t : ℂ := (n:ℂ) + 1
    have ht : t ≠ 0 := by unfold t; exact_mod_cast Nat.succ_ne_zero n
    have e : y+x+n • x = t • (x+t⁻¹ • y) := by
      rw [smul_add,smul_inv_smul₀ ht,show t • x = n • x + x from
        by rw [show t = (n:ℂ) + 1 from rfl,add_smul,one_smul,Nat.cast_smul_eq_nsmul]]
      abel
    rw [e,smul_pow]
    exact V.smul_mem _ (line V h t⁻¹)
  simpa using line V hh (-1)

end Line

variable {E : Type} [AddCommGroup E] [Module ℂ E]

/-- Ordinary homogeneous polynomial functions of degree d in the
forms from U. In characteristic zero pure powers span the symmetric power. -/
def space (U : Submodule ℂ (Dual ℂ E)) (d : ℕ) : Submodule ℂ (E → ℂ) :=
  Submodule.span ℂ ((fun μ : Dual ℂ E ↦ (⇑μ : E → ℂ)^d) '' (U : Set (Dual ℂ E)))

theorem pure {U : Submodule ℂ (Dual ℂ E)} {μ : Dual ℂ E} (h : μ ∈ U) (d : ℕ) :
    (⇑μ : E → ℂ)^d ∈ space U d :=
  Submodule.subset_span ⟨μ,h,rfl⟩

theorem finite [FiniteDimensional ℂ E] (U : Submodule ℂ (Dual ℂ E)) (d : ℕ) :
    FiniteDimensional ℂ (space U d) := by
  let F : Dual ℂ E →ₗ[ℂ] (E → ℂ) :=
    { toFun := fun f ↦ f
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have h : space U d ≤ F.range ^ d := by
    apply Submodule.span_le.mpr
    rintro _ ⟨μ,_,rfl⟩
    exact Submodule.pow_mem_pow F.range (show (⇑μ : E → ℂ) ∈ F.range from ⟨μ,rfl⟩) d
  have hf := Module.Finite.iff_fg.mp (inferInstance : Module.Finite ℂ F.range)
  have := Module.Finite.of_fg (hf.pow d)
  exact FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

end BMSZ.Counting.Continuation.AV.Powers
