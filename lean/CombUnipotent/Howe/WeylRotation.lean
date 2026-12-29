import CombUnipotent.Howe.WeylEquivariance

/-!
# The symplectic action on generated Weyl operators

Restrict to the generated subalgebra whenever the ambient algebra
is larger. Comparing two joint presentations makes a change of
generators act on the generated operators themselves.
-/

noncomputable section
namespace BMSZ.Howe
open Module LinearMap
open scoped Classical

variable {E D : Type} [AddCommGroup E] [Module ℂ E] [Ring D] [Algebra ℂ D]
  {B : LinearMap.BilinForm ℂ E}

namespace CCR

variable (a : CCR B D) {n m : ℕ} {u v : D}

def restrict : CCR B a.algebra where
  gen := a.gen.codRestrict a.algebra.toSubmodule fun x ↦ (a.element x).prop
  relation x y := Subtype.ext (a.relation x y)

theorem restrict_full : a.restrict.algebra = ⊤ := by
  have h := a.restrict.image a a.algebra.val (fun x ↦ rfl)
  apply eq_top_iff.mpr
  rintro u _
  have hu : u.val ∈ a.restrict.algebra.map a.algebra.val := h.symm ▸ u.prop
  obtain ⟨v,hv,e⟩ := hu
  exact (show v = u from Subtype.ext e) ▸ hv

variable (R : Module.End ℂ E) (r : ∀ x y, B (R x) (R y) = B x y)

def transformed (r : ∀ x y, B (R x) (R y) = B x y) : CCR B D where
  gen := a.gen.comp R
  relation x y := by rw [coe_comp,Function.comp_apply,Function.comp_apply,
    a.relation,r]

variable [FiniteDimensional ℂ E] [Nontrivial D]
  (hB : B.Nondegenerate) (full : a.algebra = ⊤)

def allOperators (full : a.algebra = ⊤) : a.algebra ≃ₐ[ℂ] D :=
  AlgEquiv.ofBijective a.algebra.val
    ⟨fun _ _ h ↦ Subtype.ext h,fun u ↦ ⟨⟨u,full.ge trivial⟩,rfl⟩⟩

def rotate (r : ∀ x y, B (R x) (R y) = B x y)
    (hB : B.Nondegenerate) (full : a.algebra = ⊤) : D →ₐ[ℂ] D :=
  ((a.transformed R r).algebra.val.comp
    (a.comparison (a.transformed R r) hB).toAlgHom).comp (a.allOperators full).symm.toAlgHom

include hB full r in
theorem rotate_gen (x : E) : a.rotate R r hB full (a.gen x) = a.gen (R x) := by
  have h : (a.allOperators full).symm (a.gen x) = a.element x :=
    (a.allOperators full).symm_apply_eq.mpr rfl
  rw [rotate,AlgHom.comp_apply,AlgEquiv.toAlgHom_apply,h,AlgHom.comp_apply,
    AlgEquiv.toAlgHom_apply,a.comparison_element]
  rfl

omit [FiniteDimensional ℂ E] [Nontrivial D] in
include full in
theorem gen_ext {F : Type} [Ring F] [Algebra ℂ F] {f g : D →ₐ[ℂ] F}
    (h : ∀ x, f (a.gen x) = g (a.gen x)) : f = g := by
  have he : f.comp a.algebra.val = g.comp a.algebra.val := a.ext h
  ext u
  exact DFunLike.congr_fun he ⟨u,full.ge trivial⟩

end CCR
end BMSZ.Howe
