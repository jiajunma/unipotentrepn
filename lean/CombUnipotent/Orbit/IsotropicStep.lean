import CombUnipotent.Orbit.UnitVectors

/-! # First isotropic line or quaternionic line, in all four form conventions -/

noncomputable section

namespace BMSZ.Orbit.Isotropic
open Module LinearMap ClassicalSpace Hermitian
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}

theorem from_grades {x y : V} (hx : x ∈ Module.End.eigenspace C.S 1)
    (hy : y ∈ Module.End.eigenspace C.S (-1)) (hu : C.h x x = 1) (hv : C.h y y = 1) :
    x+y ≠ 0 ∧ C.B (x+y) (C.J (x+y)) = 0 := by
  have hh := C.H_orthogonal hx hy
  have hk : C.H y x = 0 := by rw [← C.H_conj,hh,map_zero]
  have he : C.H x x = 1 := (C.H_of_mem_positive hx x).trans hu
  have hf : C.H y y = -1 := by rw [C.H_of_mem_negative hy,hv]
  constructor
  · intro hn
    have ht := (signatureForm C).add x y x
    rw [hn,Hermitian.zero_left,signature_apply,signature_apply,he,hk] at ht
    norm_num at ht
  · have ht : (signatureForm C).B (x+y) (x+y) = 0 := by
      rw [Hermitian.add,Hermitian.add_right,Hermitian.add_right,
        signature_apply,signature_apply,signature_apply,signature_apply,he,hf,hh,hk]
      ring
    rw [signature_apply,H] at ht
    exact (mul_eq_zero.mp ht).resolve_left C.phase_ne_zero

theorem real_vector (hj : JSquare false C.J) (hp : 0 < C.gradingSignature.1)
    (hq : 0 < C.gradingSignature.2) :
    ∃ x : V, x ≠ 0 ∧ C.J x = x ∧ C.B x x = 0 := by
  unfold gradingSignature at hp hq
  rcases C.d_cases with hd|hd
  · obtain ⟨x,hx,hjx,hu⟩ := C.metric_pos.fixed hp (stable_grade hd (map_one _)) hj C.J_unit
    obtain ⟨y,hy,hjy,hv⟩ := C.metric_pos.fixed hq
      (stable_grade hd (by simp)) hj C.J_unit
    have he : C.J (x+y) = x+y := by rw [map_add,hjx,hjy]
    obtain ⟨hn,ht⟩ := from_grades hx hy hu hv
    rw [he] at ht
    exact ⟨_,hn,he,ht⟩
  · obtain ⟨x,hx,hu⟩ := C.metric_pos.unit hp
    have hv : C.h (C.J x) (C.J x) = 1 := by rw [C.h_J,show C.h x x = 1 from hu,map_one]
    have he : C.J (x+C.J x) = x+C.J x := by rw [map_add,hj,show jsign false = 1 from rfl,one_smul,add_comm]
    obtain ⟨hn,ht⟩ := from_grades hx (negative_of_pos hd hx) hu hv
    rw [he] at ht
    exact ⟨_,hn,he,ht⟩

theorem real_line (hj : JSquare false C.J) (hp : 0 < C.gradingSignature.1)
    (hq : 0 < C.gradingSignature.2) :
    ∃ P, Isotropic C P ∧ finrank ℂ P = 1 := by
  obtain ⟨x,hn,hj,hx⟩ := real_vector hj hp hq
  refine ⟨ℂ ∙ x,⟨?_,?_⟩,finrank_span_singleton hn⟩
  · intro y hy
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smulₛₗ,hj]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · intro u hu v hv
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hv
    simp [hx]

variable [FiniteDimensional ℂ V]

/-- In O* take two orthogonal positive vectors before applying J to
the second. Using only one would in general fail B(x,x)=0. -/
theorem quaternionic_vector (hj : C.ε * C.d = -1) (hp : 2 ≤ C.gradingSignature.1)
    (hq : 2 ≤ C.gradingSignature.2) : ∃ x : V, x ≠ 0 ∧ C.B x x = 0 ∧ C.B x (C.J x) = 0 := by
  unfold gradingSignature at hp hq
  rcases C.d_cases with hd|hd
  · obtain ⟨x,hx,hu⟩ := C.metric_pos.unit (lt_of_lt_of_le (by decide : 0 < 2) hp)
    obtain ⟨y,hy,hv⟩ := C.metric_pos.unit (lt_of_lt_of_le (by decide : 0 < 2) hq)
    obtain ⟨hn,ht⟩ := from_grades hx hy hu hv
    have he := C.B_swap (x+y) (x+y)
    rw [hd,mul_one] at hj
    rw [hj,neg_one_mul] at he
    exact ⟨x+y,hn,neg_eq_self.mp he.symm,ht⟩
  · obtain ⟨x,hx,y,hy,hu,hv,ho⟩ := C.metric_pos.pair hp
    have hf := negative_of_pos hd hy
    have hm : C.h (C.J y) (C.J y) = 1 := by rw [C.h_J,show C.h y y = 1 from hv,map_one]
    obtain ⟨hn,ht⟩ := from_grades hx hf hu hm
    have hoo : C.B x (C.J y) = 0 := by
      have h := (C.H_of_mem_positive hx y).trans ho
      exact (mul_eq_zero.mp h).resolve_left C.phase_ne_zero
    have h₁ := C.B_zero_of_grades hx hx (by norm_num [hd])
    have h₂ := C.B_zero_of_grades hf hf (by norm_num [hd])
    have h₃ : C.B (C.J y) x = 0 := by rw [C.B_swap,hoo,mul_zero]
    refine ⟨_,hn,?_,ht⟩
    simp [h₁,h₂,h₃,hoo]

theorem quaternionic_line (hj : C.ε * C.d = -1) (hp : 2 ≤ C.gradingSignature.1)
    (hq : 2 ≤ C.gradingSignature.2) :
    ∃ P, Isotropic C P ∧ finrank ℂ P = 2 := by
  obtain ⟨x,hn,hu,hv⟩ := quaternionic_vector hj hp hq
  have hjj (y : V) : C.J (C.J y) = -y := by rw [C.J_sq,hj,neg_one_smul]
  have hh := Stable.pair hjj x
  have hn' : C.J x ≠ 0 := fun h ↦ hn (C.J_injective (by rw [h,map_zero]))
  refine ⟨_,⟨hh,?_⟩,?_⟩
  · intro u ha v hb
    have hd : C.B (C.J x) x = 0 := by rw [C.B_swap,hv,mul_zero]
    have he : C.B (C.J x) (C.J x) = 0 := by rw [C.B_J,hu,map_zero]
    obtain ⟨a,ha₀,b,hb',rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨c,hc,d,hd',rfl⟩ := Submodule.mem_sup.mp hb
    obtain ⟨i,rfl⟩ := Submodule.mem_span_singleton.mp ha₀
    obtain ⟨j,rfl⟩ := Submodule.mem_span_singleton.mp hb'
    obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp hc
    obtain ⟨l,rfl⟩ := Submodule.mem_span_singleton.mp hd'
    simp [hu,hv,hd,he]
  · have ha := stable_even hj hh
    have hb := Submodule.finrank_sup_add_finrank_inf_eq (ℂ ∙ x) (ℂ ∙ C.J x)
    have hc := Submodule.finrank_mono (le_sup_left : ℂ ∙ x ≤ ℂ ∙ x ⊔ ℂ ∙ C.J x)
    rw [finrank_span_singleton hn,finrank_span_singleton hn'] at hb
    rw [finrank_span_singleton hn] at hc
    omega

end BMSZ.Orbit.Isotropic
