import CombUnipotent.Analysis.CartanConjugacyKAK

/-! # Orthogonal projection on a classical space and the compact phase change -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open ClassicalSpace Module Polar.Conjugacy
open scoped ComplexConjugate InnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {U W : Submodule ℂ V}

structure Projector (C : ClassicalSpace V) (U : Submodule ℂ V) where
  op : Module.End ℂ V
  mem : ∀ x, op x ∈ U
  ortho : ∀ x y, y ∈ U → C.h (x-op x) y = 0

namespace Projector

theorem exists_projector [FiniteDimensional ℂ V] (C : ClassicalSpace V) (U : Submodule ℂ V) :
    Nonempty (Projector C U) := by
  let _ : NormedAddCommGroup V := C.polarInner.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore C.polarInner.toCore
  refine ⟨U.starProjection.toLinearMap,fun x ↦ (U.orthogonalProjectionOnto x).property,?_⟩
  intro x y hy
  exact (U.mem_orthogonal _).mp (Submodule.sub_starProjection_mem_orthogonal x) y hy

variable (P : Projector C U)

theorem unique (x y : V) (hy : y ∈ U) (h : ∀ z ∈ U, C.h (x-y) z = 0) : P.op x = y := by
  apply sub_eq_zero.mp
  by_contra hn
  have hm := U.sub_mem (P.mem x) hy
  apply hnz C hn
  have he := congrArg₂ (· - ·) (h _ hm) (P.ortho x _ hm)
  rw [sub_self] at he
  unfold ClassicalSpace.h at he ⊢
  rw [← LinearMap.sub_apply,← map_sub,← map_sub,sub_sub_sub_cancel_left] at he
  exact he

theorem fixes {x : V} (hx : x ∈ U) : P.op x = x :=
  P.unique x x hx (by intro z _; simp [ClassicalSpace.h])

theorem kills (x : V) (h : ∀ z ∈ U, C.h x z = 0) : P.op x = 0 :=
  P.unique x 0 U.zero_mem (by intro z hz; rw [sub_zero]; exact h z hz)

theorem grade (hl : ∀ x ∈ U, C.L x ∈ U) (x : V) : P.op (C.L x) = C.L (P.op x) := by
  apply P.unique _ _ (hl _ (P.mem x))
  intro z hz
  have he : z = C.L (C.d • C.L z) := by
    rw [map_smul,C.L_sq,smul_smul,C.d_sq,one_smul]
  rw [← map_sub,he,hL]
  exact P.ortho _ _ (U.smul_mem _ (hl z hz))

theorem real (Q : Projector C W) (h : W = U.map C.J) (x : V) :
    Q.op (C.J x) = C.J (P.op x) := by
  subst W
  apply Q.unique _ _ ⟨_,P.mem _,rfl⟩
  rintro _ ⟨z,hz,rfl⟩
  rw [← map_sub,hJ,P.ortho x z hz,map_zero]

def phase (c : ℂ) : Module.End ℂ V := LinearMap.id - P.op + c • P.op

theorem phase_apply (c : ℂ) (x : V) : P.phase c x = x-P.op x + c • P.op x := rfl

theorem phase_unitary {c : ℂ} (hc : conj c * c = 1) (x y : V) :
    C.h (P.phase c x) (P.phase c y) = C.h x y := by
  have ha : C.h (P.op x) (y-P.op y) = 0 := by
    rw [← C.h_conj,P.ortho _ _ (P.mem x),map_zero]
  have hb := P.ortho x _ (P.mem y)
  have add₁ (a b z : V) : C.h (a+b) z = C.h a z + C.h b z := by simp [ClassicalSpace.h]
  have add₂ (a b z : V) : C.h z (a+b) = C.h z a + C.h z b := by simp [ClassicalSpace.h]
  rw [phase_apply,phase_apply,add₁,add₂,add₂,hsmul',hb,hsmul,ha,hsmul,hsmul',
    ← mul_assoc,mul_comm c (conj c),hc]
  simp only [mul_zero,add_zero,zero_add,one_mul]
  have he := congrArg₂ C.h (sub_add_cancel x (P.op x)) (sub_add_cancel y (P.op y))
  rwa [add₁,add₂,add₂,hb,ha,add_zero,zero_add] at he

end Projector
end BMSZ.Analysis.SectionTen.Moment.Fock
