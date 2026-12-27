import CombUnipotent.Moment.OrthogonalSum

/-! # Splitting off a nondegenerate graded subspace -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Space

variable {ε d : ℂ} {V W U : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]

structure Regular (C : Space ε d V) (P : Submodule ℂ V) : Prop where
  stable (x : V) : x ∈ P → C.S x ∈ P
  nd : (C.B.restrict P).Nondegenerate

namespace Regular

variable {C : Space ε d V} {P : Submodule ℂ V} (h : C.Regular P)

def space : Space ε d P where
  B := C.B.restrict P
  S := C.S.restrict h.stable
  nd := h.nd
  swap x y := C.swap x y
  inv x := Subtype.ext (C.inv x)
  mult x y := C.mult x y

variable [FiniteDimensional ℂ V]

include h in
theorem compl : IsCompl P (C.B.orthogonal P) :=
  LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate C.reflexive h.nd

include h in
theorem other : C.Regular (C.B.orthogonal P) := by
  constructor
  · intro x hx y hy
    rw [← C.inv y,C.mult,hx (C.S y) (h.stable y hy),mul_zero]
  · rw [LinearMap.BilinForm.restrict_nondegenerate_iff_isCompl_orthogonal C.reflexive,
      LinearMap.BilinForm.orthogonal_orthogonal C.nd C.reflexive]
    exact h.compl.symm

def join := Submodule.prodEquivOfIsCompl _ _ h.compl

theorem join_iso : (h.space.sum h.other.space).Isometry C h.join := by
  constructor
  · rintro ⟨x,y⟩ ⟨v,w⟩
    change C.B (x.val + y.val) (v.val + w.val) = C.B x v + C.B y w
    rw [map_add C.B,LinearMap.add_apply,map_add,map_add,w.prop _ x.prop,
      C.reflexive _ _ (y.prop _ v.prop),add_zero,zero_add]
  · exact fun x ↦ map_add C.S x.1.val x.2.val

theorem dimensions (a : ℂ) : h.space.dim a + h.other.space.dim a = C.dim a := by
  rw [← dim_sum,h.join_iso.dim_eq]

variable {Q : Submodule ℂ V} (k : C.Regular Q)

/-- Graded Witt extension on a nondegenerate subspace, with the given action
on that entire subspace fixed in advance. -/
theorem extend (e : P ≃ₗ[ℂ] Q) (he : h.space.Isometry k.space e) :
    ∃ g : V ≃ₗ[ℂ] V, C.Isometry C g ∧ ∀ x : P, g x = (e x).val := by
  have hdim (a : ℂ) : h.other.space.dim a = k.other.space.dim a := by
    have hu := h.dimensions a
    rw [he.dim_eq] at hu
    exact Nat.add_left_cancel (hu.trans (k.dimensions a).symm)
  obtain ⟨t,ht⟩ := (h.other.space.classification k.other.space).mpr ⟨hdim _,hdim _⟩
  let g := (h.join.symm.trans (e.prodCongr t)).trans k.join
  refine ⟨g,(h.join_iso.symm.trans (he.sum ht)).trans k.join_iso,?_⟩
  intro x
  have h₀ : h.join (x,0) = x.val := add_zero _
  have hx : h.join.symm x.val = (x,0) := h.join.symm_apply_eq.mpr h₀.symm
  simp only [g,LinearEquiv.trans_apply,hx,LinearEquiv.prodCongr_apply,map_zero]
  exact add_zero _

end Regular

end Space

end BMSZ.Moment
