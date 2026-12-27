import CombUnipotent.Analysis.CompactVacuumReflections

/-! # Generation by squares and representatives of real reflections -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Two

open RootDensity Heisenberg ClassicalSpace OrthogonalSum

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W}

namespace Inactive
open Polar.Conjugacy Module
open scoped ComplexConjugate



theorem sign_real {u : ℂ} (h : u = 1 ∨ u = -1) : conj u = u := by
  rcases h with rfl|rfl <;> simp

variable [FiniteDimensional ℂ V]

theorem generate (hd : C.d = 1) (Q : C.realGroup → Prop)
    (hs : ∀ k : C.realGroup, k.val ∈ C.compactGroup → Q (k*k))
    (hr : C.ε = 1 → ∀ (u : ℂ), u = 1 ∨ u = -1 → ∀ (x : V), RealUnit C u x →
      ∀ r : C.realGroup, r.val ∈ C.compactGroup → (∀ v, r.val v = phaseLine C x (-1) v) → Q r)
    (hm : ∀ r : C.realGroup, r.val ∈ C.compactGroup → ∀ a : C.realGroup, a.val ∈ C.compactGroup →
      Q r → Q (r*a) → Q a) (a : C.realGroup) (ha : a.val ∈ C.compactGroup) : Q a := by
  by_cases hi : Function.Injective (shift a)
  · obtain ⟨k,hk,rfl⟩ := square a ha hi
    exact hs k hk
  obtain ⟨x,u,hx,hu,hl,h⟩ := grade_minus a ha hd hi
  rcases C.ε_cases with he|he
  · obtain ⟨y,hy,hj,hy',h'⟩ := real_scale hd he _ (compatible_shift a ha).real hx h
      (sign_real hu) hl
    obtain ⟨z,hz,hn⟩ := scale_unit C hy
    have hv : RealUnit C u (z • y) := ⟨by rw [map_smulₛₗ,hz,hj],by rw [map_smul,hy',smul_comm],hn⟩
    obtain ⟨r,hk,hr',ht⟩ := hv.remove a ha hd (sign_real hu) (by rw [map_smul,h',smul_zero])
    apply hm r hk a ha (hr he u hu _ hv r hk hr')
    exact generate hd Q hs hr hm (r*a) (C.compactGroup.mul_mem hk ha)
  obtain ⟨z,_,hn⟩ := scale_unit C hx
  have he' : C.L (z • x) = u • z • x := by rw [map_smul,hl,smul_comm]
  obtain ⟨r,hk,ht⟩ := remove_pair a ha hd he (sign_real hu) he' hn (by rw [map_smul,h,smul_zero])
  apply hm (r*r) (C.compactGroup.mul_mem hk hk) a ha (hs r hk)
  exact generate hd Q hs hr hm ((r*r)*a) (C.compactGroup.mul_mem (C.compactGroup.mul_mem hk hk) ha)
termination_by finrank ℂ (LinearMap.ker (shift a))
decreasing_by all_goals exact Submodule.finrank_lt_finrank_of_lt ht

end Inactive
end BMSZ.Analysis.Symplectic.Two
