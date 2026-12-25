import CombUnipotent.Orbit.ResidualForm

/-! # Unit vectors for the positive form of Lemma 4.1 -/

noncomputable section

namespace BMSZ
open Module LinearMap Orbit Orbit.Hermitian
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {P : Submodule ℂ V} {Q : Hermitian V} {J : V →ₗ⋆[ℂ] V}

namespace Orbit.Hermitian

/-- The inner product is taken linear in the first variable. -/
def Positive (Q : Hermitian V) := ∀ x, x ≠ 0 → 0 < Q.val x

theorem unit_scale {x : V} (hx : 0 < Q.val x) :
    ∃ r : ℝ, Q.B ((r : ℂ) • x) ((r : ℂ) • x) = 1 := by
  refine ⟨(Real.sqrt (Q.val x))⁻¹,?_⟩
  have hn : (↑(Q.val x) : ℂ) = Q.B x x := Complex.conj_eq_iff_re.mp (Q.herm _ _)
  rw [Q.smul,Q.smul_right,Complex.conj_ofReal,← mul_assoc,← Complex.ofReal_mul,
    ← mul_inv,← pow_two,Real.sq_sqrt hx.le,← hn,Complex.ofReal_inv,inv_mul_cancel₀]
  exact_mod_cast hx.ne'

theorem has_vector (hd : 0 < finrank ℂ P) : ∃ x ∈ P, x ≠ 0 := by
  apply Submodule.exists_mem_ne_zero_of_ne_bot
  rintro rfl; simp at hd

theorem Positive.unit (h : Positive Q) (hd : 0 < finrank ℂ P) : ∃ x ∈ P, Q.B x x = 1 := by
  obtain ⟨x,hx,hn⟩ := has_vector hd
  obtain ⟨r,hr⟩ := unit_scale (h x hn)
  exact ⟨_,P.smul_mem _ hx,hr⟩

theorem Positive.fixed (h : Positive Q) (hd : 0 < finrank ℂ P) (hp : Stable J P)
    (hs : JSquare false J) (he : ∀ x y, Q.B (J x) (J y) = conj (Q.B x y)) :
    ∃ x ∈ P, J x = x ∧ Q.B x x = 1 := by
  obtain ⟨x,hx,hn⟩ := has_vector hd
  obtain ⟨y,hy,hf,hh⟩ := fixed_positive (δ := 1) hp hs he hx (by rw [one_mul]; exact h x hn)
  rw [one_mul] at hh
  obtain ⟨r,hr⟩ := unit_scale hh
  exact ⟨_,P.smul_mem _ hy,by rw [map_smulₛₗ,hf,Complex.conj_ofReal],hr⟩

theorem Positive.pair [FiniteDimensional ℂ V] (h : Positive Q) (hd : 2 ≤ finrank ℂ P) :
    ∃ x ∈ P, ∃ y ∈ P, Q.B x x = 1 ∧ Q.B y y = 1 ∧ Q.B x y = 0 := by
  obtain ⟨x,hx,he⟩ := h.unit (lt_of_lt_of_le (by decide : 0 < 2) hd)
  have hn : x ≠ 0 := by rintro rfl; simp at he
  have hi := Q.perp_bound P (ℂ ∙ x)
  rw [finrank_span_singleton hn] at hi
  obtain ⟨y,⟨hy,hp⟩,hf⟩ := h.unit
    (by omega : 0 < finrank ℂ (P ⊓ Q.perp (ℂ ∙ x) : Submodule ℂ V))
  exact ⟨x,hx,y,hy,he,hf,Q.swap_zero (hp x (Submodule.mem_span_singleton_self _))⟩

theorem J_orthogonal (hs : JSquare true J) (he : ∀ x y, Q.B (J x) (J y) = conj (Q.B x y))
    (x : V) : Q.B x (J x) = 0 := by
  have ht := he x (J x)
  rw [hs,Q.herm,Q.smul_right,jsign_conj,show jsign true = -1 from rfl,neg_one_mul] at ht
  exact Q.swap_zero (neg_eq_self.mp ht)

end Orbit.Hermitian

namespace ClassicalSpace

def metric (C : ClassicalSpace V) : Hermitian V where
  B := C.h
  add x y z := by simp [h]
  smul a x y := by simp [h]
  herm := C.h_conj

theorem metric_pos (C : ClassicalSpace V) : Positive C.metric := fun _ hx ↦ C.h_pos hx

theorem h_J (C : ClassicalSpace V) (x y : V) : C.h (C.J x) (C.J y) = conj (C.h x y) := by
  rw [h,h,← C.comm,C.B_J]

theorem J_unit (C : ClassicalSpace V) : ∀ x y, C.metric.B (C.J x) (C.J y) = conj (C.metric.B x y) :=
  C.h_J

theorem stable_grade (hd : C.d = 1) {a : ℂ} (ha : conj a = a) :
    Stable C.J (Module.End.eigenspace C.S a) := by
  intro x hx
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  have he := C.J_S x
  rw [hd,one_smul,hx,map_smulₛₗ,ha] at he
  exact he.symm

theorem negative_of_pos (hd : C.d = -1) {x : V} (hx : x ∈ Module.End.eigenspace C.S 1) :
    C.J x ∈ Module.End.eigenspace C.S (-1) :=
  (C.gradingExchange hd ⟨x,hx⟩).property

end ClassicalSpace
end BMSZ
