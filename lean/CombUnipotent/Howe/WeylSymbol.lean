import CombUnipotent.Howe.WeylComparison

/-!
# The leading polynomial of a Weyl word

Evaluate the iterated commutator in the one-dimensional space of
constants. The factorial normalization makes concatenation correspond
to ordinary multiplication. On a filtration piece, the scalar extraction
does not depend on a choice of complement.
-/

noncomputable section
namespace BMSZ.Howe
open Module LinearMap
open scoped Classical

variable {E D : Type} [AddCommGroup E] [Module ℂ E] [Ring D] [Algebra ℂ D]
  {B : LinearMap.BilinForm ℂ E}

namespace CCR

variable (a : CCR B D) {n m : ℕ} {u v : D}
variable [Nontrivial D]

def readScalar (D : Type) [Ring D] [Algebra ℂ D] [Nontrivial D] : Module.Dual ℂ D :=
  (Projective.exists_dual_eq_one ℂ (one_ne_zero : (1 : D) ≠ 0)).choose

theorem read_one : readScalar D 1 = 1 :=
  (Projective.exists_dual_eq_one ℂ (one_ne_zero : (1 : D) ≠ 0)).choose_spec

def symbol (n : ℕ) : D →ₗ[ℂ] E → ℂ where
  toFun u x := (n.factorial : ℂ)⁻¹ * readScalar D ((a.delta x ^ n) u)
  map_add' u v := by ext x; simp [mul_add]
  map_smul' c u := by ext x; simp [mul_left_comm]

theorem evaluate (hu : u ∈ a.piece n) (x : E) :
    (a.delta x ^ n) u = ((n.factorial : ℂ) * a.symbol n u x) • (1 : D) := by
  obtain ⟨c,hc⟩ := a.constant (a.leading x hu)
  have h : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  change _ = (_ * (_ * readScalar D ((a.delta x ^ n) u))) • (1 : D)
  rw [← hc,map_smul,read_one,smul_eq_mul,mul_one,mul_inv_cancel_left₀ h]

theorem symbol_recover (hu : u ∈ a.piece n) {x : E} {c : ℂ}
    (he : (a.delta x ^ n) u = ((n.factorial : ℂ) * c) • (1 : D)) :
    a.symbol n u x = c := by
  rw [a.evaluate hu] at he
  have h : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  exact mul_left_cancel₀ h (smul_left_injective ℂ one_ne_zero he)

theorem zero_symbol (hu : u ∈ a.piece n) : a.symbol (n+1) u = 0 := by
  ext x
  change _ * readScalar D ((a.delta x ^ (n+1)) u) = 0
  rw [a.vanish x hu,map_zero,mul_zero]

theorem symbol_iff [FiniteDimensional ℂ E] (hB : B.Nondegenerate)
    (hu : u ∈ a.piece (n+1)) : a.symbol (n+1) u = 0 ↔ u ∈ a.piece n := by
  refine ⟨fun h ↦ a.drop hB hu ?_,a.zero_symbol⟩
  intro x
  rw [a.evaluate hu,h,Pi.zero_apply,mul_zero,zero_smul]

theorem symbol_one : a.symbol 0 1 = 1 := by
  ext x
  exact a.symbol_recover (a.unit_mem 0) (by simp)

theorem symbol_step (y : E) (hu : u ∈ a.piece n) :
    a.symbol (n+1) (a.gen y * u) = (fun x ↦ B x y) * a.symbol n u := by
  ext x
  apply a.symbol_recover (a.left y hu)
  rw [a.iterate,a.vanish x hu,mul_zero,add_zero,a.evaluate hu,smul_smul,smul_smul,
    Pi.mul_apply,Nat.factorial_succ,Nat.cast_mul]
  congr 1
  ring

theorem linear_symbol (x : E) : a.symbol 1 (a.gen x) = fun y ↦ B y x := by
  simpa only [mul_one,a.symbol_one] using a.symbol_step x (a.unit_mem 0)

end CCR
end BMSZ.Howe
