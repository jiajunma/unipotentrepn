import CombUnipotent.Analysis.OpenCellCompactCayleyLift

/-! # Infinitesimal isometries commuting with the auxiliary operators -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace Cayley
variable {W I : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (F : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (a : I → W →ₗ[ℝ] W)

def lie : Submodule ℝ (W →L[ℝ] W) where
  carrier := {X | (∀ u v, F (X u) v + F u (X v) = 0) ∧ ∀ i x, X (a i x) = a i (X x)}
  zero_mem' := ⟨by simp,by simp⟩
  add_mem' {X Y} h k := by
    refine ⟨fun u v ↦ ?_,fun i x ↦ ?_⟩
    · simp only [add_apply,map_add,LinearMap.add_apply,
        add_add_add_comm (F (X u) v),h.1,k.1,add_zero]
    · simp only [add_apply,map_add,h.2,k.2]
  smul_mem' c X h := by
    refine ⟨fun u v ↦ ?_,fun i x ↦ ?_⟩
    · simp only [smul_apply,map_smul,LinearMap.smul_apply,← smul_add,h.1,smul_zero]
    · simp only [smul_apply,map_smul,h.2]

def group (A : W →L[ℝ] W) : Prop :=
  (∀ x y, F (A x) (A y) = F x y) ∧ ∀ i x, A (a i x) = a i (A x)

theorem skew_forward (X : W →L[ℝ] W) (hX : X ∈ lie F a) (hu : IsUnit (1-X)) :
    group F a (forward X) := by
  have h (x : W) : forward X (x-X x) = x+X x := by
    change (forward X * (1-X)) x = _
    rw [forward,mul_assoc,Ring.inverse_mul_cancel _ hu,mul_one]
    rfl
  have hs (x : W) : ∃ u, u - X u = x := by
    refine ⟨Ring.inverse (1-X) x,?_⟩
    change ((1-X) * Ring.inverse (1-X)) x = x
    rw [Ring.mul_inverse_cancel _ hu]
    rfl
  constructor
  · intro x y
    obtain ⟨u,rfl⟩ := hs x
    obtain ⟨v,rfl⟩ := hs y
    rw [h,h]
    simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply]
    linarith [hX.1 u v]
  · intro i x
    obtain ⟨u,rfl⟩ := hs x
    rw [h,map_sub,← hX.2,h,map_add,hX.2]

theorem group_back (g : W →L[ℝ] W) (hg : group F a g) (hu : IsUnit (g+1)) :
    read g ∈ lie F a := by
  have h (x : W) : back g (g x+x) = g x-x := by
    change (back g * (g+1)) x = _
    rw [back,mul_assoc,Ring.inverse_mul_cancel _ hu,mul_one]
    rfl
  have hs (x : W) : ∃ u, g u+u = x := by
    refine ⟨Ring.inverse (g+1) x,?_⟩
    change ((g+1) * Ring.inverse (g+1)) x = x
    rw [Ring.mul_inverse_cancel _ hu]
    rfl
  apply (lie F a).smul_mem
  constructor
  · intro x y
    obtain ⟨u,rfl⟩ := hs x
    obtain ⟨v,rfl⟩ := hs y
    rw [h,h]
    simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,hg.1]
    abel
  · intro i x
    obtain ⟨u,rfl⟩ := hs x
    rw [h,map_add,← hg.2,h,map_sub,hg.2]
end Cayley
end Compact
end BMSZ.Analysis.OpenCell
