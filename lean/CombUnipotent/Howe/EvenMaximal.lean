import CombUnipotent.Howe.EvenSimple
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-! # Maximal kernels of quadratic Weyl realizations -/

noncomputable section
namespace BMSZ.Howe.CCR
open Module LinearMap
open scoped Classical

variable {E D : Type} [AddCommGroup E] [Module ℂ E] [Ring D] [Algebra ℂ D]
  {B : LinearMap.BilinForm ℂ E} (a : CCR B D)

variable [Nontrivial D] [FiniteDimensional ℂ E] (hB : B.Nondegenerate)
  {R : Type} [Ring R] [Algebra ℂ R] (w : R →ₐ[ℂ] D)

include hB in
theorem quadratic_maximal (ha : w.range ≤ a.algebra)
    (h : ∀ x y, ∀ u ∈ w.range, a.gen x * u * a.gen y ∈ w.range) :
    IsCoatom (TwoSidedIdeal.ker w) := by
  constructor
  · intro he
    have e : w 1 = 0 := (TwoSidedIdeal.mem_ker w).mp (by rw [he]; trivial)
    exact one_ne_zero ((map_one w).symm.trans e)
  intro I hI
  by_contra hn
  apply hI.not_ge
  let J := (I.asIdeal.restrictScalars ℂ).map w.toLinearMap
  have hs : J ≤ w.range.toSubmodule := by
    rintro _ ⟨t,_,rfl⟩
    exact ⟨t,rfl⟩
  have hp : 1 ∉ J := by
    rintro ⟨t,ht,he⟩
    change w t = 1 at he
    have hm : 1-t ∈ TwoSidedIdeal.ker w := by rw [TwoSidedIdeal.mem_ker,map_sub,map_one,he,sub_self]
    exact hn (I.one_mem_iff.mp (by simpa using I.add_mem (hI.le hm) ht))
  have hl : ∀ u ∈ w.range, ∀ v ∈ J, u*v ∈ J := by
    rintro _ ⟨r,rfl⟩ _ ⟨t,ht,rfl⟩
    exact ⟨_,I.mul_mem_left r t ht,map_mul w r t⟩
  have hr : ∀ v ∈ J, ∀ u ∈ w.range, v*u ∈ J := by
    rintro _ ⟨t,ht,rfl⟩ _ ⟨r,rfl⟩
    exact ⟨_,I.mul_mem_right t r ht,map_mul w t r⟩
  intro t ht
  rw [TwoSidedIdeal.mem_ker]
  exact a.even_simple h hl hr hB hs ha hp ⟨t,ht,rfl⟩

end BMSZ.Howe.CCR
