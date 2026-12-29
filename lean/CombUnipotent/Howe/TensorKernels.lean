import CombUnipotent.Howe.TraceInteraction
import CombUnipotent.Howe.SheetSubspaces
import CombUnipotent.Analysis.ThetaPropagation

/-!
# A polynomial relation from ascending chains of invariant kernels

For an operator on Hom, take the vectors whose every rank-one map
is killed. If the operator commutes with the compact and diagonal
Lie actions these subspaces are invariant. Multiplication of two
polynomials gives a common upper bound for their kernels.
-/

noncomputable section
namespace BMSZ.AC

open Module LinearMap Analysis.Polar.Lie Analysis.RootDensity
open ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.HarishChandra
open scoped ComplexConjugate

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X]
  {Q : ClassicalSpace V} {s : Cover G Q} {R : Signature}

open Polynomial

theorem polynomial_commutes {T U : Module.End ℂ X} (h : Commute T U) (p : Polynomial ℂ) :
    Commute (aeval T p) U := by
  symm
  change _ * _ = _ * _
  apply LinearMap.ext
  intro x
  exact eval_intertwine U (M := ⊤) (A := T) (B := T) (fun _ _ ↦ Submodule.mem_top)
    (fun y _ ↦ DFunLike.congr_fun h.symm.eq y) p (Submodule.mem_top)

variable {T : Module.End ℂ (V →ₗ[ℂ] X)}

theorem rank_kernel_diagonal {a : Module.End ℂ V} {b : Module.End ℂ X}
    (h : Commute T (diagonal a b)) (x : X) (hx : x ∈ rankKernel T) :
    b x ∈ rankKernel T := by
  intro l
  have e : l.smulRight (b x) = diagonal a b (l.smulRight x) + (l.comp a).smulRight x := by
    ext v
    rw [LinearMap.add_apply,diagonal_apply,LinearMap.smulRight_apply,LinearMap.smulRight_apply,
      LinearMap.smulRight_apply,LinearMap.smulRight_apply,map_smul,LinearMap.comp_apply,
      sub_add_cancel]
  rw [e,map_add,show T (diagonal a b _) = diagonal a b (T _) from
    DFunLike.congr_fun h.eq (l.smulRight x),hx _,hx _,map_zero,add_zero]

theorem rank_kernel_mul (p q : Polynomial ℂ) :
    rankKernel (aeval T p) ≤ rankKernel (aeval T (q * p)) := by
  intro x hx l
  rw [map_mul,mul_apply_eq_comp,hx l,map_zero]

theorem HC.invariant_kernel [FiniteDimensional ℂ V] (M : HC s X) (hs : Sheet s)
    {u : s.realCompact →* Module.End ℂ V}
    (hK : ∀ k, Commute T (homAction u (M.K.comp s.realCompact.subtype) k))
    (hD : ∀ Z : real Q, Commute T (diagonal Z.val (M.realD Z)))
    (p : Polynomial ℂ) : M.Invariant (rankKernel (aeval T p)) :=
  ⟨M.reg.stable hs (rank_kernel_stable (fun k ↦ polynomial_commutes (hK k) p)),
   M.of_real (fun Z ↦ rank_kernel_diagonal (polynomial_commutes (hD Z) p))⟩

theorem HC.uniform_relation [FiniteDimensional ℂ V] (M : HC s X)
    (h : WellFounded ((· > ·) : M.Parts → _ → Prop))
    (hi : ∀ p : Polynomial ℂ, M.Invariant (rankKernel (aeval T p)))
    (hl : ∀ x, ∃ p : Polynomial ℂ, p ≠ 0 ∧ x ∈ rankKernel (aeval T p)) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ aeval T p = 0 := by
  let U (p : Polynomial ℂ) : M.Parts := ⟨rankKernel (aeval T p),hi p⟩
  let S : Set M.Parts := {Y | ∃ p : Polynomial ℂ, p ≠ 0 ∧ U p = Y}
  obtain ⟨_,⟨p,hp,rfl⟩,hm⟩ := h.has_min S ⟨U 1,1,one_ne_zero,rfl⟩
  have hz : ⊤ ≤ rankKernel (aeval T p) := by
    intro x _
    obtain ⟨q,hq,hx⟩ := hl x
    have he : U p = U (q*p) := (show U p ≤ U (q*p) from rank_kernel_mul _ _).eq_or_lt.resolve_right
      (hm _ ⟨_,mul_ne_zero hq hp,rfl⟩)
    change x ∈ (U p).val
    rw [he,mul_comm]
    exact rank_kernel_mul _ _ hx
  exact ⟨p,hp,LinearMap.ext fun f ↦ rank_kernel_iff.mp hz f
    (mem_maps.mpr fun _ ↦ Submodule.mem_top)⟩

end BMSZ.AC
