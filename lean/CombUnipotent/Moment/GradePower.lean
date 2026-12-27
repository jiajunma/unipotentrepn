import CombUnipotent.Moment.Attainment
import CombUnipotent.Orbit.Signed

/-! # Ranks on the two eigenspaces of each power image -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Signed
open ClassicalSpace SYD

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

variable {e : Module.End ℂ V}

theorem stable_image (he : e ∈ C.p) (n : ℕ) {x : V} (hx : x ∈ range (e^n)) :
    C.S x ∈ range (e^n) := by
  induction n generalizing x with
  | zero => exact ⟨_,rfl⟩
  | succ n ih =>
    rw [pow_succ',Module.End.mul_eq_comp,range_comp] at hx ⊢
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨-C.S y,Submodule.neg_mem _ (ih hy),by rw [map_neg,he.2]⟩

def part (e : Module.End ℂ V) (n : ℕ) (a : ℂ) :=
  eigenspace C.S a ⊓ range (e^n)

theorem part_image (he : e ∈ C.p) (n : ℕ) {a : ℂ} (ha : a*a = 1) :
    (part C e n a).map e = part C e (n+1) (-a) := by
  unfold part
  rw [pow_succ',Module.End.mul_eq_comp,range_comp]
  ext x
  constructor
  · rintro ⟨y,⟨hy,h⟩,rfl⟩
    refine ⟨mem_eigenspace_iff.mpr ?_,⟨y,h,rfl⟩⟩
    rw [he.2,mem_eigenspace_iff.mp hy,map_smul,neg_smul]
  · rintro ⟨hx,y,hy,rfl⟩
    change e y ∈ eigenspace C.S (-a) at hx
    rw [mem_eigenspace_iff,he.2,neg_smul,neg_inj] at hx
    refine ⟨(2 : ℂ)⁻¹ • (y + a • C.S y),⟨?_,?_⟩,?_⟩
    · apply Submodule.smul_mem
      rw [mem_eigenspace_iff,map_add,map_smul,C.S_sq,smul_add,smul_smul,ha,one_smul,add_comm]
    · exact Submodule.smul_mem _ _ (Submodule.add_mem _ hy
        (Submodule.smul_mem _ _ (stable_image C he n hy)))
    · rw [map_smul,map_add,map_smul,hx,smul_smul,ha,one_smul,
        ← two_smul ℂ,inv_smul_smul₀ two_ne_zero]

theorem rank_step [FiniteDimensional ℂ V] (he : e ∈ C.p) (n : ℕ) {a : ℂ} (ha : a*a = 1) :
    finrank ℂ (part C e n a) = finrank ℂ (C.kernelEnd e n a) +
      finrank ℂ (part C e (n+1) (-a)) := by
  let P := part C e n a
  have hk : (ker e).comap P.subtype = (C.kernelEnd e n a).comap P.subtype := by
    ext x
    exact ⟨fun h ↦ ⟨⟨h,x.prop.1⟩,x.prop.2⟩,fun h ↦ h.1.1⟩
  have hle : C.kernelEnd e n a ≤ P := fun _ h ↦ ⟨h.1.2,h.2⟩
  have h := (e.domRestrict P).finrank_range_add_finrank_ker
  rw [ker_domRestrict,hk,(Submodule.comapSubtypeEquivOfLe hle).finrank_eq,
    range_domRestrict,part_image C he n ha,add_comm] at h
  exact h.symm

end Signed

end BMSZ.Moment
