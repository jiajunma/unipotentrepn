import CombUnipotent.Howe.WeylDelta
import CombUnipotent.Howe.Products

/-!
# Polarizing the top commutator of a Weyl word

Use coefficient extraction over the complex numbers in the ambient
algebra itself. This argument requires no basis or topology on that
algebra.
-/

noncomputable section
namespace BMSZ.Howe
open Module LinearMap
open scoped Classical

variable {E D : Type} [AddCommGroup E] [Module ℂ E] [Ring D] [Algebra ℂ D]
  {B : LinearMap.BilinForm ℂ E}

namespace CCR

variable (a : CCR B D) {n m : ℕ} {u v : D}

theorem mixed_zero (h : ∀ x, (a.delta x ^ (n+1)) u = 0) (y x : E) :
    (a.delta x ^ n) (a.delta y u) = 0 := by
  let c (k : ℕ) : D :=
    (a.delta x ^ k * a.delta y ^ (n+1-k) * (↑((n+1).choose k) : Module.End ℂ D)) u
  have he (t : ℂ) : (∑ i ∈ Finset.range (n+1+1), t ^ i • c i) =
      (a.delta (t • x + y) ^ (n+1)) u := by
    rw [map_add,map_smul,((a.commute x y).smul_left t).add_pow,LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_pow,smul_mul_assoc,smul_mul_assoc,LinearMap.smul_apply]
  have hg : c n ∈ (⊥ : Submodule ℂ D) :=
    Fischer.extract c (Nat.le_succ n) fun t ↦ by rw [he,h];exact Submodule.zero_mem _
  change c n = 0 at hg
  have eq : (n+1).choose n = n+1 := by
    rw [← Nat.choose_symm (Nat.le_succ n),show n.succ - n = 1 by omega,Nat.choose_one_right]
  simp only [c,Nat.add_sub_cancel_left,pow_one,mul_apply_eq_comp,eq,natCast_apply_eq_smul,
    map_nsmul] at hg
  rw [← Nat.cast_smul_eq_nsmul ℂ] at hg
  exact (smul_eq_zero.mp hg).resolve_left (by exact_mod_cast Nat.succ_ne_zero n)

theorem mixed_iff (n : ℕ) (u : D) :
    (∀ x, (a.delta x ^ (n+1)) u = 0) ↔
      ∀ y x, (a.delta x ^ n) (a.delta y u) = 0 := by
  refine ⟨a.mixed_zero,fun h x ↦ ?_⟩
  rw [pow_succ,mul_apply_eq_comp,h]

end CCR
end BMSZ.Howe
