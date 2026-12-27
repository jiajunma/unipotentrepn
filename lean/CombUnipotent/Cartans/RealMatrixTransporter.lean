import CombUnipotent.Cartans.RealMatrixAllCartans

/-! # Real and special orthogonal transporters of subgroups -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End FormData Change
variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H K N : Subgroup (V ≃ₗ[ℂ] V)} {f g : V ≃ₗ[ℂ] V}

/-- A real group element carrying one subgroup onto the other. -/
structure Sends (C : ClassicalSpace V) (f : V ≃ₗ[ℂ] V) (H K : Subgroup (V ≃ₗ[ℂ] V)) : Prop where
  real : f ∈ C.realGroup
  forward : ∀ h ∈ H, ∃ k ∈ K, ∀ x, f (h x) = k (f x)
  back : ∀ k ∈ K, ∃ h ∈ H, ∀ x, f (h x) = k (f x)

def Orth (C : ClassicalSpace V) (H K : Subgroup (V ≃ₗ[ℂ] V)) := ∃ f, Sends C f H K
def Special (C : ClassicalSpace V) (H K : Subgroup (V ≃ₗ[ℂ] V)) :=
  ∃ f, Sends C f H K ∧ LinearMap.det f.toLinearMap = 1

def Reversing (C : ClassicalSpace V) (H : Subgroup (V ≃ₗ[ℂ] V)) :=
  ∃ f, Sends C f H H ∧ LinearMap.det f.toLinearMap = -1

namespace Sends

theorem refl (C : ClassicalSpace V) (H : Subgroup (V ≃ₗ[ℂ] V)) : Sends C 1 H H :=
  ⟨C.realGroup.one_mem,fun h hh ↦ ⟨h,hh,fun _ ↦ rfl⟩,fun h hh ↦ ⟨h,hh,fun _ ↦ rfl⟩⟩

theorem symm (h : Sends C f H K) : Sends C f.symm K H := by
  have hi (a b : V ≃ₗ[ℂ] V) (he : ∀ x, f (a x) = b (f x)) (x : V) :
      f.symm (b x) = a (f.symm x) := by
    apply f.injective
    rw [he,f.apply_symm_apply,f.apply_symm_apply]
  refine ⟨C.realGroup.inv_mem h.real,?_,?_⟩
  · intro b hb
    obtain ⟨a,ha,he⟩ := h.back b hb
    exact ⟨a,ha,hi a b he⟩
  · intro a ha
    obtain ⟨b,hb,he⟩ := h.forward a ha
    exact ⟨b,hb,hi a b he⟩

theorem trans (h : Sends C f H K) (k : Sends C g K N) : Sends C (f.trans g) H N := by
  refine ⟨C.realGroup.mul_mem k.real h.real,?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,he⟩ := h.forward a ha
    obtain ⟨c,hc,hf⟩ := k.forward b hb
    exact ⟨c,hc,fun x ↦ (congrArg g (he x)).trans (hf _)⟩
  · intro c hc
    obtain ⟨b,hb,hf⟩ := k.back c hc
    obtain ⟨a,ha,he⟩ := h.back b hb
    exact ⟨a,ha,fun x ↦ (congrArg g (he x)).trans (hf _)⟩
end Sends

theorem trans_det (f g : V ≃ₗ[ℂ] V) :
    LinearMap.det (f.trans g).toLinearMap = LinearMap.det g.toLinearMap *
      LinearMap.det f.toLinearMap := LinearMap.det_comp _ _

theorem symm_det (f : V ≃ₗ[ℂ] V) :
    LinearMap.det f.symm.toLinearMap * LinearMap.det f.toLinearMap = 1 := by
  rw [← trans_det,LinearEquiv.self_trans_symm]
  exact LinearMap.det_id

end BMSZ.Counting.RealMatrix.Regular
