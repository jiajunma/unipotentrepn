import CombUnipotent.Analysis.IntegralFockProjection

/-! # Simultaneous scalar rotations on an isotropic graded subspace -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open ClassicalSpace Module Polar.Conjugacy
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem rotate (C : ClassicalSpace V) (U : Submodule ℂ V)
    (hl : ∀ x ∈ U, C.L x ∈ U) (hb : ∀ x ∈ U, ∀ y ∈ U, C.B x y = 0)
    (c : ℂ) (hc : conj c * c = 1) :
    ∃ e : V ≃ₗ[ℂ] V, e ∈ C.compactGroup ∧ ∀ x ∈ U, e x = c • x := by
  let W := U.map C.J
  have hw : U = W.map C.J := by
    ext x
    constructor
    · intro hx
      refine ⟨_,⟨_,U.smul_mem (C.ε*C.d) hx,rfl⟩,?_⟩
      rw [C.J_sq, smul_smul, mul_mul_mul_comm C.ε C.d C.ε C.d, C.ε_sq, C.d_sq, mul_one, one_smul]
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      rw [C.J_sq]
      exact U.smul_mem _ hx
  have hL' : ∀ x ∈ W, C.L x ∈ W := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,hl _ hx,C.comm x⟩
  have ho : ∀ x ∈ U, ∀ y ∈ W, C.h x y = 0 := by
    rintro x hx _ ⟨y,hy,rfl⟩
    rw [ClassicalSpace.h,C.J_sq,map_smul,hb _ (hl x hx) y hy,smul_zero]
  obtain ⟨P⟩ := Projector.exists_projector C U
  obtain ⟨Q⟩ := Projector.exists_projector C W
  have pq (x : V) : P.op (Q.op x) = 0 :=
    P.kills _ (fun z hz ↦ by rw [← C.h_conj,ho _ hz _ (Q.mem x),map_zero])
  let A := (P.phase c).comp (Q.phase (conj c))
  have hh (x y : V) : C.h (A x) (A y) = C.h x y := by
    have hc' : conj (conj c) * conj c = 1 := by rw [starRingEnd_self_apply,mul_comm,hc]
    exact (P.phase_unitary hc _ _).trans (Q.phase_unitary hc' x y)
  have ha (x : V) : A x = x-Q.op x + conj c • Q.op x - P.op x + c • P.op x := by
    simp only [A,LinearMap.comp_apply,Projector.phase_apply,map_add,map_sub,map_smul,pq,
      smul_zero,sub_zero,add_zero]
    abel
  have hg (x : V) : A (C.L x) = C.L (A x) := by
    simp only [ha,P.grade hl,Q.grade hL',map_add,map_sub,map_smul]
  have hr (x : V) : A (C.J x) = C.J (A x) := by
    simp only [ha,P.real Q rfl,Q.real P hw,map_add,map_sub,map_smulₛₗ,starRingEnd_self_apply]
    abel
  have hi : Function.Injective A := by
    intro x y h
    exact h_ext C (fun z ↦ by rw [← hh x z,← hh y z,h])
  let e := LinearEquiv.ofBijective A ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  have he : e ∈ C.isometryGroup := by
    intro x y
    obtain ⟨v,rfl⟩ := L_surj C x
    obtain ⟨w,rfl⟩ := C.J_surjective y
    change C.B (A (C.L v)) (A (C.J w)) = _
    rw [hg,hr]
    exact hh v w
  refine ⟨e,⟨⟨he,fun x ↦ (hr x).symm⟩,fun x ↦ (hg x).symm⟩,?_⟩
  intro x hx
  change A x = _
  rw [ha,Q.kills x (ho _ hx),P.fixes hx,smul_zero,sub_zero,add_zero,sub_self,zero_add]

theorem phase_nontrivial (d : ℕ) (hd : 0 < d) :
    ∃ c : ℂ, conj c * c = 1 ∧ c^d ≠ 1 := by
  let t := Real.pi / (d:ℝ)
  refine ⟨Complex.exp (t * Complex.I),?_,?_⟩
  · rw [← Complex.exp_conj,← Complex.exp_add]
    simp
  · have h : (d:ℂ) * (t * Complex.I) = Real.pi * Complex.I := by
      rw [← mul_assoc,show (d:ℂ) * (t:ℂ) = Real.pi by
        rw [← Complex.ofReal_natCast,← Complex.ofReal_mul]
        exact congrArg Complex.ofReal (mul_div_cancel₀ _ (by exact_mod_cast hd.ne'))]
    rw [← Complex.exp_natCast_mul,h,Complex.exp_pi_mul_I]
    norm_num

end BMSZ.Analysis.SectionTen.Moment.Fock
