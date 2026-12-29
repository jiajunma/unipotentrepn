import CombUnipotent.Howe.WeylPolynomial

/-!
# Equivariance of the graded symbol

An algebra map taking generators to generators preserves the
filtration. Equivariance of the top coefficient follows by taking
its iterated commutator with the transformed generator.
-/

noncomputable section
namespace BMSZ.Howe
open Module LinearMap
open scoped Classical

variable {E D : Type} [AddCommGroup E] [Module ℂ E] [Ring D] [Algebra ℂ D]
  {B : LinearMap.BilinForm ℂ E}

namespace CCR

variable (a : CCR B D) {n m : ℕ} {u v : D}

variable {F : Type} [Ring F] [Algebra ℂ F] (b : CCR B F)
  (f : D →ₐ[ℂ] F) (R : Module.End ℂ E)
  (h : ∀ x, f (a.gen x) = b.gen (R x))

include h

theorem map_piece (hu : u ∈ a.piece n) : f u ∈ b.piece n := by
  induction n generalizing u with
  | zero =>
    obtain ⟨c,rfl⟩ := a.constant hu
    rw [map_smul,map_one]
    exact Submodule.smul_mem _ _ (b.unit_mem 0)
  | succ n ih =>
    apply a.step hu
    · exact fun x hx ↦ b.increasing (Nat.le_succ n) (ih hx)
    · intro y x hx
      rw [map_mul,h]
      exact b.left _ (ih hx)
    intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy

theorem map_delta (x : E) (u : D) (n : ℕ) :
    f ((a.delta x ^ n) u) = (b.delta (R x) ^ n) (f u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,
      delta_apply,delta_apply,map_sub,map_mul,map_mul,h,ih]

variable [Nontrivial D] [Nontrivial F]

theorem map_symbol (hu : u ∈ a.piece n) (x : E) :
    b.symbol n (f u) (R x) = a.symbol n u x := by
  apply b.symbol_recover (a.map_piece b f R h hu)
  rw [← a.map_delta b f R h,a.evaluate hu,map_smul,map_one]

end CCR
end BMSZ.Howe
