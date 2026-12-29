import CombUnipotent.Howe.HomAction

/-!
# Removing the self-adjoint and compact components

A linear functional which changes sign under the bilinear adjoint
and kills the compact Lie algebra only sees the noncompact summand
of the skew part. The representative is independent of the functional.
-/

noncomputable section
namespace BMSZ.ClassicalSpace
open Module
open LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (C : ClassicalSpace V)

theorem compact_commutes_L {A : End ℂ V} (h : A ∈ C.k) (x : V) :
    C.L (A x) = A (C.L x) := by
  rw [← C.theta_L, (C.mem_k.mp h).2]

variable [FiniteDimensional ℂ V]

theorem skew_part_mem (A : End ℂ V) :
    (2 : ℂ)⁻¹ • (A - C.bilAdjoint C A) ∈ C.g := by
  apply C.g.smul_mem
  intro x y
  rw [LinearMap.sub_apply, LinearMap.sub_apply, sub_left, sub_right,
    C.bilAdjoint_spec, C.B_swap y (C.bilAdjoint C A x), C.bilAdjoint_spec, C.B_swap x (A y),
    ← mul_assoc, C.ε_sq, one_mul]
  abel

theorem noncompact_representative (A : End ℂ V) :
    ∃ X ∈ C.p, ∀ l : Dual ℂ (End ℂ V), l (C.bilAdjoint C A) = -l A →
      (∀ Y ∈ C.k, l Y = 0) → l X = l A := by
  let Z := (2 : ℂ)⁻¹ • (A - C.bilAdjoint C A)
  have hz := C.skew_part_mem A
  refine ⟨C.noncompactPart Z, C.noncompactPart_mem hz, fun l hadj hk ↦ ?_⟩
  have h := congrArg l (C.cartan_sum Z)
  rw [map_add, hk _ (C.compactPart_mem hz), zero_add] at h
  rw [h]
  unfold Z
  rw [map_smul, map_sub, hadj, sub_neg_eq_add, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero]

end BMSZ.ClassicalSpace
