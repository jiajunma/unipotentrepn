import CombUnipotent.Annihilator.EigenBasis

/-!
# Projecting a single vector onto a prescribed Cartan weight

The operator can depend on the vector. For this reason no completion
of the Cartan enveloping algebra is necessary. Its normalization works
on the target weight in every module.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag
variable {ι : Type} {M : Fibre D.U} {b : Basis ι ℂ M.V} {ω : ι → B.Weight}

def FixesWeight (B : Flag D) (μ : B.Weight) (u : D.U) : Prop :=
  ∀ (N : Fibre D.U) (x : N.V), x ∈ B.spaceAt N μ → N.d u x = x

/-- The linear interpolation factor separating a weight from μ. -/
def interpolate (B : Flag D) (μ ν : B.Weight) (H : B.h) : D.U :=
  (μ H - ν H)⁻¹ • (D.gen H.val - algebraMap ℂ D.U (ν H))

theorem interpolate_apply (μ ν τ : B.Weight) (H : B.h) {x : M.V}
    (hx : x ∈ B.spaceAt M τ) :
    M.d (B.interpolate μ ν H) x = ((μ H - ν H)⁻¹ * (τ H - ν H)) • x := by
  rw [interpolate,map_smul,LinearMap.smul_apply,map_sub,LinearMap.sub_apply,hx H,
    AlgHom.commutes,mul_smul,sub_smul]
  rfl

theorem interpolate_fixes (μ ν : B.Weight) {H : B.h} (hne : μ H ≠ ν H) :
    B.FixesWeight μ (B.interpolate μ ν H) := by
  intro N x hx
  rw [interpolate_apply μ ν μ H hx,inv_mul_cancel₀ (sub_ne_zero.mpr hne),one_smul]

namespace EigenBasis
variable (h : B.EigenBasis (M := M) b ω)
include h

theorem erase (μ : B.Weight) (s : Finset ι) :
    ∃ u, B.FixesWeight μ u ∧ ∀ i ∈ s, ω i ≠ μ → M.d u (b i) = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,?_,by simp⟩
    intro N x _
    rw [map_one,one_apply_eq_self]
  | @insert i s _ ih =>
    obtain ⟨u,hu,hz⟩ := ih
    by_cases he : ω i = μ
    · refine ⟨u,hu,fun j hj hn ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (hn he).elim
      exact hz j hj hn
    have hne : (⇑μ : B.h → ℂ) ≠ ⇑(ω i) := fun e ↦ he (DFunLike.coe_injective e.symm)
    obtain ⟨H,hH⟩ := Function.ne_iff.mp hne
    refine ⟨u * B.interpolate μ (ω i) H,?_,?_⟩
    · intro N x hx
      rw [map_mul,mul_apply_eq_comp,interpolate_fixes μ (ω i) hH N x hx,hu N x hx]
    intro j hj hn
    rw [map_mul,mul_apply_eq_comp,interpolate_apply μ (ω i) (ω j) H (h j),map_smul]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [sub_self,mul_zero,zero_smul]
    rw [hz j hj hn,smul_zero]

theorem project (μ : B.Weight) (x : M.V) :
    ∃ u, B.FixesWeight μ u ∧ M.d u x ∈ B.spaceAt M μ := by
  obtain ⟨u,hu,hz⟩ := h.erase μ (b.repr x).support
  refine ⟨u,hu,?_⟩
  rw [← decomposition b x,map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [map_smul]
  by_cases he : ω i = μ
  · have e : b i ∈ B.spaceAt M μ := he ▸ h i
    rw [hu M _ e]
    exact Submodule.smul_mem _ _ e
  rw [hz i hi he,smul_zero]
  exact Submodule.zero_mem _

end EigenBasis
end Flag
end BMSZ.Counting.Continuation.AV
