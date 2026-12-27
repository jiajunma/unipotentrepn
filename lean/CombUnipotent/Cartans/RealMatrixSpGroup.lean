import CombUnipotent.Cartans.RealMatrixSpNormalizer
import CombUnipotent.Cartans.RealMatrixDetActive
import CombUnipotent.Orbit.QuaternionicDeterminant

/-! # The normalizer in the actual real group -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Standard
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData
variable {I : Type}

open Lines Sum
variable {t s r : ℕ} {A : Type}

open Module.End Regular Change
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {E : ClassicalSpace W}
  {H : Subgroup (V ≃ₗ[ℂ] V)} {N : Subgroup (W ≃ₗ[ℂ] W)}

def normalizer (C : ClassicalSpace V) (H : Subgroup (V ≃ₗ[ℂ] V)) :=
  C.realGroup ⊓ Subgroup.normalizer (H : Set (V ≃ₗ[ℂ] V))

theorem equiv_conjugate (f h k : V ≃ₗ[ℂ] V) :
    (∀ x, f (h x) = k (f x)) ↔ f * h * f⁻¹ = k := by
  rw [mul_inv_eq_iff_eq_mul]
  exact ⟨fun h ↦ LinearEquiv.ext h,fun e x ↦ DFunLike.congr_fun e x⟩

theorem sends_iff (f : V ≃ₗ[ℂ] V) : Sends C f H H ↔ f ∈ normalizer C H := by
  constructor
  · intro hf
    refine ⟨hf.real,Subgroup.mem_normalizer_iff.mpr fun h ↦ ⟨fun hh ↦ ?_,fun hh ↦ ?_⟩⟩
    · obtain ⟨k,hk,he⟩ := hf.forward h hh
      rwa [(equiv_conjugate _ _ _).mp he]
    · obtain ⟨k,hk,he⟩ := hf.back _ hh
      have hkh := mul_left_cancel (mul_right_cancel ((equiv_conjugate _ _ _).mp he))
      rwa [← hkh]
  · rintro ⟨hf,hn⟩
    have hc := Subgroup.mem_normalizer_iff.mp hn
    refine ⟨hf,fun h hh ↦ ⟨_,(hc h).mp hh,(equiv_conjugate _ _ _).mpr rfl⟩,?_⟩
    intro k hk
    have he : f * (f⁻¹ * k * f) * f⁻¹ = k := by group
    exact ⟨_,(hc _).mpr (he.symm ▸ hk),(equiv_conjugate _ _ _).mpr he⟩

theorem special [FiniteDimensional ℂ V] {K : Subgroup (V ≃ₗ[ℂ] V)}
    (he : C.d = 1 → C.ε = -1) : Regular.Special C H K ↔ Regular.Orth C H K := by
  constructor
  · rintro ⟨f,hf,_⟩
    exact ⟨f,hf⟩
  · rintro ⟨f,hf⟩
    refine ⟨f,hf,?_⟩
    rcases mul_self_eq_one_iff.mp C.d_sq with hd|hd
    · exact Orbit.det_quaternionic (by rw [he hd,hd,mul_one]) hf.real
    · exact C.real_det_one hd ⟨_,hf.real⟩

end BMSZ.Counting.RealMatrix.Standard
