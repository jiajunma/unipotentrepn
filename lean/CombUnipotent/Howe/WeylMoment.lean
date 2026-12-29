import CombUnipotent.Howe.WeylGeneration

/-!
# The quadratic symbol of an infinitesimal oscillator

If commutation with an operator acts linearly on the letters then
the operator has degree at most two. Its second commutator determines
the symbol with the sign and factor dictated by the chosen relation.
-/

noncomputable section
namespace BMSZ.Howe
open Module LinearMap
open scoped Classical

variable {E D : Type} [AddCommGroup E] [Module ℂ E] [Ring D] [Algebra ℂ D]
  {B : LinearMap.BilinForm ℂ E}

namespace CCR

variable (a : CCR B D) {n m : ℕ} {u v : D}

def moves (u : D) (T : Module.End ℂ E) : Prop :=
  ∀ x, u * a.gen x - a.gen x * u = a.gen (T x)

variable {T : Module.End ℂ E}

theorem delta_moves (h : a.moves u T) (x : E) : a.delta x u = -a.gen (T x) := by
  rw [a.delta_apply,← h,neg_sub]

theorem twice (h : a.moves u T) (x : E) :
    (a.delta x ^ 2) u = -(B x (T x)) • (1 : D) := by
  rw [sq,mul_apply_eq_comp,a.delta_moves h,map_neg,a.delta_gen,neg_smul]

theorem cut [FiniteDimensional ℂ E] (hB : B.Nondegenerate)
    (hu : u ∈ a.algebra) (ht : ∀ x, (a.delta x ^ (n+1)) u = 0) :
    u ∈ a.piece n := by
  obtain ⟨k,hk⟩ := a.finite_degree hu
  induction k with
  | zero => exact a.increasing (Nat.zero_le _) hk
  | succ k ih =>
    by_cases h : k < n
    · exact a.increasing h hk
    apply ih
    apply a.drop hB hk
    intro x
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
    rw [show n + l + 1 = l + (n+1) by omega,pow_add,mul_apply_eq_comp,ht,map_zero]

theorem order_two [FiniteDimensional ℂ E] (hB : B.Nondegenerate)
    (hu : u ∈ a.algebra) (h : a.moves u T) : u ∈ a.piece 2 := by
  apply a.cut hB hu
  intro x
  rw [pow_succ',mul_apply_eq_comp,a.twice h,map_smul,a.delta_one,smul_zero]

variable [Nontrivial D]

theorem quadratic_symbol [FiniteDimensional ℂ E] (hB : B.Nondegenerate)
    (hu : u ∈ a.algebra) (h : a.moves u T) (x : E) :
    (-2 : ℂ) * a.symbol 2 u x = B x (T x) := by
  have e := a.twice h x
  rw [a.evaluate (a.order_two hB hu h)] at e
  have e' := smul_left_injective ℂ (one_ne_zero : (1 : D) ≠ 0) e
  norm_num [Nat.factorial] at e'
  rw [neg_mul,e',neg_neg]

theorem moment_symbol [FiniteDimensional ℂ E] (hB : B.Nondegenerate)
    (full : a.algebra = ⊤) {S : Subalgebra ℂ D} (hu : u ∈ S) (h : a.moves u T) :
    (fun x ↦ B x (T x)) ∈ a.symbols S 2 := by
  have ha : u ∈ a.algebra := full.ge trivial
  refine ⟨(-2 : ℂ) • u,⟨Submodule.smul_mem _ _ (a.order_two hB ha h),S.smul_mem hu _⟩,?_⟩
  rw [map_smul]
  exact funext (a.quadratic_symbol hB ha h)

end CCR
end BMSZ.Howe
