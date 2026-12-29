import CombUnipotent.Homogeneous.Sequences

/-! # A rank preserving map on integral classes from an exact assignment -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

open Finsupp

variable {α : Type*} {P Q : Fibres α} {M : Type*} [AddCommGroup M]

theorem class_ext {f g : P.K →ₗ[ℤ] M} (h : ∀ i, f (P.bundle i) = g (P.bundle i)) : f = g := by
  have he : f.comp P.relations.mkQ = g.comp P.relations.mkQ := by
    apply Finsupp.lhom_ext
    intro i z
    rw [show single i z = z • single i (1:ℤ) by rw [smul_single,smul_eq_mul,mul_one],
      map_smul,map_smul]
    exact congrArg (z • ·) (h i)
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := P.relations.mkQ_surjective x
  exact LinearMap.congr_fun he v

structure Assignment (P Q : Fibres α) where
  onObj : P.ι → Q.ι
  exact : ∀ {i j k}, P.sequence i j k → Q.sequence (onObj i) (onObj j) (onObj k)
  base : ∀ i, Q.base (onObj i) = P.base i
  rank : ∀ i, finrank ℂ (Q.fibre (onObj i)) = finrank ℂ (P.fibre i)

namespace Assignment
variable (L : Assignment P Q)

def onK : P.K →ₗ[ℤ] Q.K :=
  P.relations.liftQ (Finsupp.linearCombination ℤ (fun i ↦ Q.bundle (L.onObj i))) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,k,h,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,map_add]
    simp only [linearCombination_single,one_smul,Q.bundle_add (L.exact h),sub_self])

theorem on_bundle (i : P.ι) : L.onK (P.bundle i) = Q.bundle (L.onObj i) := by
  change (Finsupp.linearCombination ℤ (fun i ↦ Q.bundle (L.onObj i))) (single i 1) = _
  rw [linearCombination_single,one_smul]

theorem weak : Q.weak.comp L.onK = P.weak := by
  apply class_ext
  intro i
  rw [comp_apply,L.on_bundle,Q.weak_bundle,P.weak_bundle,L.base,L.rank]

theorem effective {x : P.K} (hx : x ∈ P.effective) : L.onK x ∈ Q.effective := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    rw [L.on_bundle]
    exact Q.bundle_effective _ (by rw [L.rank]; exact hi)
  | zero => rw [map_zero]; exact Q.effective.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact Q.effective.add_mem hx hy

theorem monotone : Monotone L.onK := by
  intro x y h
  change L.onK y - L.onK x ∈ Q.effective
  rw [← map_sub]
  exact L.effective h

end Assignment

end BMSZ.Homogeneous
