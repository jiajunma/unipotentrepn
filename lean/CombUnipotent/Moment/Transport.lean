import CombUnipotent.Moment.ReadRanks
import CombUnipotent.Orbit.JordanSimilarity

/-! # Invariance of signed multiplicities under graded conjugation -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Signed
open ClassicalSpace SYD

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

open HalfFlag

variable {T : Module.End ℂ V} {U : Module.End ℂ W} {E : SYD} {f : V ≃ₗ[ℂ] W}

theorem part_map (hf : ∀ x, U (f x) = f (T x)) (hs : ∀ x, D.S (f x) = f (C.S x))
    (i : ℕ) (a : ℂ) : (part C T i a).map f.toLinearMap = part D U i a := by
  have hm (x : V) : f x ∈ eigenspace D.S a ↔ x ∈ eigenspace C.S a := by
    rw [mem_eigenspace_iff,mem_eigenspace_iff,hs,← map_smul,f.injective.eq_iff]
  apply le_antisymm
  · rintro _ ⟨_,⟨h,⟨x,rfl⟩⟩,rfl⟩
    exact ⟨(hm _).mpr h,_,intertwine_pow (f := f.toLinearMap) hf i x⟩
  · rintro _ ⟨h,⟨y,rfl⟩⟩
    obtain ⟨x,rfl⟩ := f.surjective y
    have hc : (U^i) (f x) = f ((T^i) x) := intertwine_pow (f := f.toLinearMap) hf i x
    rw [hc] at h ⊢
    exact ⟨_,⟨(hm _).mp h,⟨x,rfl⟩⟩,rfl⟩

theorem ranks_map (hf : ∀ x, U (f x) = f (T x)) (hs : ∀ x, D.S (f x) = f (C.S x))
    (i : ℕ) : ranks C T i = ranks D U i := by
  unfold ranks
  rw [← part_map C D hf hs,← part_map C D hf hs,f.finrank_map_eq,f.finrank_map_eq]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem Reads.transport {C : ClassicalSpace V} {D : ClassicalSpace W}
    (h : Reads C T E) (ht : T ∈ C.p) (hu : U ∈ D.p)
    (hf : ∀ x, U (f x) = f (T x)) (hs : ∀ x, D.S (f x) = f (C.S x)) :
    Reads D U E := by
  apply (reads_iff D hu).mpr
  intro n
  rw [← ranks_map C D hf hs,(reads_iff C ht).mp h]

theorem Reads.conj {C : ClassicalSpace V} (h : Reads C T E) (ht : T ∈ C.p)
    {a : V ≃ₗ[ℂ] V} (ha : a ∈ C.complexK) : Reads C (a.conj T) E := by
  apply h.transport (f := a) ht (C.conj_mem_p ha ht) _ (C.mem_complexK.mp ha).2
  intro x
  rw [LinearEquiv.conj_apply_apply,a.symm_apply_apply]

end Signed

end BMSZ.Moment
