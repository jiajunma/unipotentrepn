import CombUnipotent.Analysis.IntegralMarkReflect

/-! # Existence of all primitive determinant tests -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {e : Module.End ℂ V}


variable {v : V} {m : ℕ} {b : ℂ}

omit [FiniteDimensional ℂ V] in
theorem line_meet (U : Submodule ℂ V) {v : V} (hv : v ∉ U) :
    U ⊓ ℂ ∙ v = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hx,h⟩
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp h
  by_cases ha : a = 0
  · rw [ha,zero_smul]; exact Submodule.zero_mem _
  exact False.elim (hv (by simpa [ha] using U.smul_mem a⁻¹ hx))

namespace StringHead

variable (u : StringHead C e m b v)
include u

omit [FiniteDimensional ℂ V] in
theorem bottom_mem (n : ℕ) (a : ℂ) :
    (e^m) v ∈ C.kernelEnd e n a ↔ n ≤ m ∧ a = b := by
  rw [C.mem_kernelEnd,u.bottom,u.bottom_grade]
  constructor
  · rintro ⟨_,hs,x,hx⟩
    refine ⟨?_,(smul_left_injective ℂ u.nonzero hs).symm⟩
    by_contra! hl
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show m+1 ≤ n by omega)
    have hz := skew_pow u.tangent.1 (m+1) v ((e^k) x)
    rw [u.vanishes,BilinForm.zero_left,← mul_apply_eq_comp,← pow_add,hx] at hz
    exact u.anisotropic ((mul_eq_zero.mp hz.symm).resolve_left (by simp))
  · rintro ⟨hn,rfl⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
    exact ⟨rfl,rfl,(e^j) v,by rw [pow_add,mul_apply_eq_comp]⟩

theorem band_reflection (hr : Reflection (stringSpan e v) C g) (n : ℕ) (a : ℂ) :
    band C e g n a = if n ≤ m ∧ a = b then -1 else 1 := by
  have h := hr.central u.tangent (string_stable e v)
  rw [band,hr.det (h.stable_end n a)]
  let A := C.kernelEnd e n a
  let L := ℂ ∙ (e^m) v
  have hs : A ⊓ stringSpan e v ≤ L := by
    unfold L
    rw [← u.kernel]
    exact inf_le_inf (le_trans inf_le_left inf_le_left) le_rfl
  split
  next hz =>
    have he : A ⊓ stringSpan e v = L := le_antisymm hs
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨(u.bottom_mem n a).mpr hz, mem_string _ _ _⟩)
    change (-1:ℂ)^(finrank ℂ ↥(A ⊓ stringSpan e v)) = _
    rw [he,finrank_span_singleton u.nonzero,pow_one]
  next hz =>
    have he : A ⊓ stringSpan e v = ⊥ :=
      eq_bot_iff.mpr ((le_inf inf_le_left hs).trans
        (line_meet A (mt (u.bottom_mem n a).mp hz)).le)
    change (-1:ℂ)^(finrank ℂ ↥(A ⊓ stringSpan e v)) = _
    rw [he,finrank_bot,pow_zero]

theorem probe (hb : b = 1 ∨ b = -1) (hr : Reflection (stringSpan e v) C g) :
    Probe C e g m b := by
  refine ⟨hr.central u.tangent (string_stable e v),hb,fun n a ↦ ?_⟩
  rw [row,u.band_reflection hr,u.band_reflection hr]
  by_cases h : a = b
  · rcases lt_trichotomy n m with h'|h'|h'
    · simp [h,h'.le,h'.ne,show n+1 ≤ m from h']
    · simp [h,h']
    · simp [h,h'.ne',not_le.mpr h',show ¬ n+1 ≤ m by omega]
  · simp [h]

end StringHead

theorem probe_exists (hd : C.d = (-1:ℂ)^m) (hε : C.ε = (-1:ℂ)^m)
    (he : e ∈ C.p) (hn : IsNilpotent e) (hb : b = 1 ∨ b = -1)
    (hu : 0 < finrank ℂ (C.kernelEndPiece e m b)) :
    ∃ g ∈ C.complexK, Probe C e g m b := by
  obtain ⟨v,hv,hs,ha⟩ := primitive_witness hd hε he
    (show b*b = 1 by rcases hb with rfl|rfl <;> simp) hu
  have h : StringHead C e m b v := ⟨he,hv,hs,ha⟩
  obtain ⟨g,hg⟩ := reflection_exists h.stable (h.isCompl hn)
  exact ⟨g,hg.compact,h.probe hb hg⟩

end BMSZ.ClassicalSpace.PolarOrbit
