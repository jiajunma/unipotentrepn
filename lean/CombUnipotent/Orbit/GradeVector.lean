import CombUnipotent.Orbit.FormGraph

/-! # Matching normalized vectors in the same grade of two real forms -/

noncomputable section

namespace BMSZ.Orbit.FormGraph
open Module LinearMap ClassicalSpace Hermitian
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {a : ℂ} {P : Submodule ℂ V}

/-- A unit vector with a prescribed two by two Gram matrix on x,Jx. -/
structure GradeVector (C : ClassicalSpace V) (a : ℂ) (x : V) : Prop where
  grade : C.L x = a • x
  unit : C.h x x = 1
  cross : C.h x (C.J x) = if C.d = 1 ∧ C.ε = 1 then 1 else 0

theorem GradeVector.ne {x : V} (h : GradeVector C a x) : x ≠ 0 := by
  rintro rfl
  simpa [ClassicalSpace.h] using h.unit

theorem GradeVector.ambient {h : Adapted C P} {x : P} (hx : GradeVector h.space a x) :
    GradeVector C a x.val :=
  ⟨congrArg Subtype.val hx.grade,hx.unit,hx.cross⟩

theorem unit_grade (ha : a = 1 ∨ a = -1)
    (hp : 0 < finrank ℂ (Module.End.eigenspace C.S a)) :
    ∃ x, GradeVector C (phase C.d * a) x := by
  have hg (x : V) (hx : x ∈ Module.End.eigenspace C.S a) :
      C.L x = (phase C.d * a) • x := by
    rw [C.L_eq_phase_S,Module.End.mem_eigenspace_iff.mp hx,smul_smul]
  by_cases he : C.d = 1 ∧ C.ε = 1
  · have hj : JSquare false C.J := JSquare.of_classical (by rw [he.1,he.2,mul_one]; rfl)
    have ha' : conj a = a := by rcases ha with rfl|rfl <;> simp
    obtain ⟨x,hx,hj',hh⟩ := C.metric_pos.fixed hp (stable_grade he.1 ha') hj C.J_unit
    exact ⟨x,hg x hx,hh,by rw [hj',ite_eq_left he]; exact hh⟩
  · obtain ⟨x,hx,hh⟩ := C.metric_pos.unit hp
    have h₀ : C.B x x = 0 := by
      rcases C.d_cases with hd|hd
      · have hh := C.ε_cases.resolve_left (fun he' ↦ he ⟨hd,he'⟩)
        have hs := C.B_swap x x
        rw [hh,neg_one_mul] at hs
        exact neg_eq_self.mp hs.symm
      · exact C.B_zero_of_grades hx hx (by rcases ha with rfl|rfl <;> norm_num [hd])
    refine ⟨x,hg _ hx,hh,?_⟩
    rw [ite_eq_right he,ClassicalSpace.h,C.J_sq,hg _ hx,BilinForm.smul_left,
      BilinForm.smul_right,h₀,mul_zero,mul_zero]

theorem match_grade [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hz : C.gradingSignature = D.gradingSignature) (hd : C.d = D.d)
    (hn : 0 < finrank ℂ V) :
    ∃ a x y, GradeVector C a x ∧ GradeVector D a y := by
  have hh := C.gradingSignature_sum
  have hv : 0 < C.gradingSignature.1 ∨ 0 < C.gradingSignature.2 := by omega
  have ht : ∃ a, (a = 1 ∨ a = -1) ∧ 0 < finrank ℂ (Module.End.eigenspace C.S a) ∧
      0 < finrank ℂ (Module.End.eigenspace D.S a) := by
    rcases hv with h|h
    · exact ⟨1,.inl rfl,h,show 0 < D.gradingSignature.1 by rwa [← hz]⟩
    · exact ⟨-1,.inr rfl,h,show 0 < D.gradingSignature.2 by rwa [← hz]⟩
  obtain ⟨a,ha,hc,hd'⟩ := ht
  obtain ⟨x,hx⟩ := unit_grade ha hc
  obtain ⟨y,hy⟩ := unit_grade ha hd'
  rw [hd] at hx
  exact ⟨_,x,y,hx,hy⟩

theorem scalar (C : ClassicalSpace V) (u v x y : V) (a b c d : ℂ) :
    C.h (a • u + b • v) (c • x + d • y) =
      a * (conj c * C.h u x + conj d * C.h u y) +
      b * (conj c * C.h v x + conj d * C.h v y) := by
  change C.metric.B _ _ = _
  rw [Hermitian.add,Hermitian.smul,Hermitian.smul,Hermitian.add_right,Hermitian.add_right,
    Hermitian.smul_right,Hermitian.smul_right,Hermitian.smul_right,Hermitian.smul_right]
  rfl

/-- Add the orbit of a single vector under J and L. The generators can
coincide when both are fixed by J. -/
theorem generated {x : V} {y : W} (he : C.ε = D.ε) (hd : C.d = D.d)
    (hx : GradeVector C a x) (hy : GradeVector D a y) :
    FormGraph C D (ℂ ∙ (x,y) ⊔ ℂ ∙ (C.J x,D.J y)) := by
  let R := ℂ ∙ (x,y) ⊔ ℂ ∙ (C.J x,D.J y)
  have repr (p : V × W) (hp : p ∈ R) :
      ∃ i j : ℂ, p = (i • x + j • C.J x,i • y + j • D.J y) := by
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hp
    obtain ⟨i,rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨j,rfl⟩ := Submodule.mem_span_singleton.mp hv
    exact ⟨i,j,rfl⟩
  have mem (i j : ℂ) : (i • x + j • C.J x,i • y + j • D.J y) ∈ R :=
    Submodule.add_mem_sup
      (Submodule.smul_mem _ i (Submodule.mem_span_singleton_self _))
      (Submodule.smul_mem _ j (Submodule.mem_span_singleton_self _))
  refine ⟨he,hd,?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,j,rfl⟩ := repr p hp
    simp only [map_add,map_smulₛₗ,C.J_sq,D.J_sq,he,hd,smul_smul]
    rw [add_comm,add_comm (conj i • D.J y)]
    exact mem _ _
  · intro p hp
    obtain ⟨i,j,rfl⟩ := repr p hp
    simp only [map_add,map_smul,hx.grade,hy.grade,← C.comm,← D.comm,map_smulₛₗ,smul_smul]
    exact mem _ _
  · intro p hp q hq
    obtain ⟨i,j,rfl⟩ := repr p hp
    obtain ⟨k,l,rfl⟩ := repr q hq
    dsimp only
    rw [scalar,scalar,C.h_J,D.h_J,← C.h_conj x (C.J x),← D.h_conj y (D.J y),
      hx.unit,hy.unit,hx.cross,hy.cross,he,hd]

end BMSZ.Orbit.FormGraph
