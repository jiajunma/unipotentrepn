import CombUnipotent.Analysis.CompactVacuumMinus

/-! # Reducing the minus eigenspace by a compact correction -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Two

open RootDensity Heisenberg ClassicalSpace OrthogonalSum

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W}

namespace Inactive
open Polar.Conjugacy Module
open scoped ComplexConjugate


variable {x : V}

def Corrects (a : C.realGroup) (r : End ℂ V) : Prop :=
  ∀ v, shift a (r v - v) = 0

theorem phase_corrects (a : C.realGroup) (hx : shift a x = 0) (z : ℂ) :
    Corrects a (phaseLine C x z) := by
  intro v
  rw [phaseLine_apply,add_sub_cancel_left,map_smul,hx,smul_zero]

theorem Corrects.comp {a : C.realGroup} {r s : End ℂ V} (hr : Corrects a r) (hs : Corrects a s) :
    Corrects a (r.comp s) := by
  intro v
  rw [LinearMap.comp_apply,← sub_add_sub_cancel (r (s v)) (s v) v,map_add,hr,hs,zero_add]

theorem disjoint_shift (a : C.realGroup) (ha : a.val ∈ C.compactGroup) (x : V)
    (h : shift a (shift a x) = 0) : shift a x = 0 := by
  have he := preserves a ha (shift a x) x
  rw [compact_minus a h] at he
  have hz : C.h (shift a x) (shift a x) = 0 := by
    conv => lhs; rhs; rw [shift_apply]
    rw [hadd',← he]
    simp [ClassicalSpace.h]
  exact by_contra fun hn ↦ hnz C hn hz

theorem smaller (a : C.realGroup) (ha : a.val ∈ C.compactGroup)
    (r : C.realGroup) (hr : Corrects a r.val.toLinearMap)
    (hx : x ≠ 0) (he : shift a x = 0) (hf : r.val x = -x) :
    LinearMap.ker (shift (r*a)) < LinearMap.ker (shift a) := by
  apply lt_of_le_not_ge
  · intro v hv
    change shift (r*a) v = 0 at hv
    apply disjoint_shift a ha
    have hv' : r.val (a.val v) = -v := compact_minus (r*a) hv
    have h : shift a (r.val (a.val v) - a.val v) = 0 := hr _
    rw [hv',neg_sub_left,map_neg,neg_eq_zero,add_comm] at h
    exact h
  intro e
  have hz : shift (r*a) x = 0 := e he
  have hh : r.val (a.val x) = -x := compact_minus (r*a) hz
  rw [compact_minus _ he,map_neg,hf,neg_neg] at hh
  apply smul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hx
  rw [two_smul,← sub_neg_eq_add,← hh,sub_self]

variable [FiniteDimensional ℂ V]

theorem pair_phase {u : ℂ} (hd : C.d = 1) (he : C.ε = -1) (hu : conj u = u)
    (hl : C.L x = u • x) (hx : C.h x x = 1) :
    ∃ k : C.realGroup, k.val ∈ C.compactGroup ∧
      ∀ v, k.val v = phaseLine C x Complex.I (phaseLine C (C.J x) (-Complex.I) v) := by
  let p := (phaseLine C x Complex.I).comp (phaseLine C (C.J x) (-Complex.I))
  have hn : C.h (C.J x) (C.J x) = 1 := by rw [hJ,hx,map_one]
  have hj : C.L (C.J x) = u • C.J x := by rw [← C.comm,hl,map_smulₛₗ,hu]
  apply realize p
  · intro v
    rw [LinearMap.comp_apply,LinearMap.comp_apply,phaseLine_J,phaseLine_J,Complex.conj_I,map_neg,
      Complex.conj_I,neg_neg,C.J_sq,hd,he,mul_one,neg_one_smul,phaseLine_neg,
      phaseLine_comm (quaternionic_orth hd he x)]
  · intro v
    rw [LinearMap.comp_apply,LinearMap.comp_apply,phaseLine_L hj hu hd,phaseLine_L hl hu hd]
  intro v w
  rw [LinearMap.comp_apply,LinearMap.comp_apply,phaseLine_iso hx,phaseLine_iso hn] <;> simp

theorem remove_pair (a : C.realGroup) (ha : a.val ∈ C.compactGroup)
    {u : ℂ} (hd : C.d = 1) (he : C.ε = -1) (hu : conj u = u) (hl : C.L x = u • x)
    (hx : C.h x x = 1) (hm : shift a x = 0) :
    ∃ k : C.realGroup, k.val ∈ C.compactGroup ∧
      LinearMap.ker (shift ((k*k)*a)) < LinearMap.ker (shift a) := by
  obtain ⟨k,hk,h⟩ := pair_phase hd he hu hl hx
  have h' : Corrects a k.val.toLinearMap := by
    intro v
    have hj : shift a (C.J x) = 0 := by rw [(compatible_shift a ha).real,hm,map_zero]
    rw [LinearEquiv.coe_toLinearMap,h]
    exact (phase_corrects a hm Complex.I).comp (phase_corrects a hj (-Complex.I)) v
  refine ⟨k,hk,smaller a ha (k*k) (h'.comp h') (unit_ne hx) hm ?_⟩
  have h₁ : k.val x = Complex.I • x := by
    rw [h,phaseLine_fix (quaternionic_orth hd he x),phaseLine_self hx]
  change k.val (k.val x) = -x
  rw [h₁,map_smul,h₁,smul_smul,Complex.I_mul_I,neg_one_smul]

end Inactive
end BMSZ.Analysis.Symplectic.Two
