import CombUnipotent.Howe.WeylTranspose

/-!
# Removing the scalar ambiguity of an infinitesimal operator

The sum of a quadratic generator and its transpose is scalar.
A symplectic change of letters commuting with its linear action
therefore fixes the entire operator, including the scalar term.
-/

noncomputable section
namespace BMSZ.Howe
open Module LinearMap
open scoped Classical

variable {E D : Type} [AddCommGroup E] [Module ℂ E] [Ring D] [Algebra ℂ D]
  {B : LinearMap.BilinForm ℂ E}

namespace CCR

variable (a : CCR B D) {n m : ℕ} {u v : D}

variable [FiniteDimensional ℂ E] [Nontrivial D] (hB : B.Nondegenerate) (full : a.algebra = ⊤)
  {T : Module.End ℂ E}
include hB full

theorem transpose_natural (f : D →ₐ[ℂ] D) (R : Module.End ℂ E)
    (h : ∀ x, f (a.gen x) = a.gen (R x)) (u : D) :
    a.transpose hB full (f u) = f (a.transpose hB full u) := by
  have hu : u ∈ Algebra.adjoin ℂ (Set.range a.gen) := full.ge trivial
  induction hu using Algebra.adjoin_induction with
  | mem t ht =>
    obtain ⟨x,rfl⟩ := ht
    rw [h,a.transpose_gen,a.transpose_gen,map_smul,h]
  | algebraMap c =>
    rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,a.transpose_scalar,map_smul,map_one]
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | mul x y _ _ hx hy => rw [map_mul,a.transpose_mul,hx,hy,a.transpose_mul,map_mul]

theorem transpose_moves (h : a.moves u T) (x : E) :
    a.delta x (a.transpose hB full u) = a.gen (T x) := by
  have e := congrArg (a.transpose hB full) (h x)
  rw [map_sub,a.transpose_mul,a.transpose_mul,a.transpose_gen,a.transpose_gen,
    smul_mul_assoc,mul_smul_comm,← smul_sub] at e
  exact smul_right_injective _ Complex.I_ne_zero e

theorem transpose_sum (h : a.moves u T) :
    ∃ c : ℂ, c • (1 : D) = a.transpose hB full u + u := by
  refine a.centralizer_scalar (full.ge trivial) ?_ hB
  intro x
  apply sub_eq_zero.mp
  change a.delta x (a.transpose hB full u + u) = 0
  rw [map_add,a.transpose_moves hB full h,a.delta_moves h,add_neg_cancel]

theorem fixed_of_moves (h : a.moves u T) (R : Module.End ℂ E) (hr : Function.Surjective R)
    (e : ∀ y, T (R y) = R (T y)) (f : D →ₐ[ℂ] D)
    (b : ∀ y, f (a.gen y) = a.gen (R y)) : f u = u := by
  have hd : ∀ x, Commute (a.gen x) (f u - u) := by
    intro x
    obtain ⟨y,rfl⟩ := hr x
    apply sub_eq_zero.mp
    change a.delta (R y) (f u - u) = 0
    rw [map_sub,delta_moves _ h,e,← b,delta_apply,← b,← map_mul,← map_mul,
      ← map_sub,← a.delta_apply,a.delta_moves h,map_neg,sub_self]
  obtain ⟨c,hc⟩ := a.centralizer_scalar (full.ge trivial) hd hB
  obtain ⟨d,hdu⟩ := a.transpose_sum hB full h
  have hf := congrArg f hdu
  rw [map_smul,map_one,map_add,← a.transpose_natural hB full f R b] at hf
  have he : a.transpose hB full (f u - u) = f u - u := by
    rw [← hc,a.transpose_scalar]
  rw [map_sub] at he
  have hz : (2 : ℂ) • (f u - u) = 0 := by
    calc
      _ = (a.transpose hB full (f u) - a.transpose hB full u) + (f u - u) := by
        rw [he,two_smul]
      _ = (a.transpose hB full (f u) + f u) - (a.transpose hB full u + u) := by abel
      _ = 0 := by rw [← hf,← hdu,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (by norm_num))

end CCR
end BMSZ.Howe
