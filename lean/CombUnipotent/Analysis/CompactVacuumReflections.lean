import CombUnipotent.Analysis.CompactVacuumReduction

/-! # Reflection representatives in the two real grades -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Two

open RootDensity Heisenberg ClassicalSpace OrthogonalSum

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W}

namespace Inactive
open Polar.Conjugacy Module
open scoped ComplexConjugate


variable {x y : V} {u : ℂ}

structure RealUnit (C : ClassicalSpace V) (u : ℂ) (x : V) : Prop where
  real : C.J x = x
  grade : C.L x = u • x
  unit : C.h x x = 1

theorem hsub (C : ClassicalSpace V) (x y z) : C.h (x-y) z = C.h x z - C.h y z := by
  simp [ClassicalSpace.h]

theorem hsub' (C : ClassicalSpace V) (x y z) : C.h x (y-z) = C.h x y - C.h x z := by
  simp [ClassicalSpace.h]

theorem RealUnit.swap (hx : RealUnit C u x) (hy : RealUnit C u y) : C.h y x = C.h x y := by
  rw [← C.h_conj,← hJ,hx.real,hy.real]

theorem RealUnit.bisector (hx : RealUnit C u x) (hy : RealUnit C u y) (he : x ≠ y) :
    ∃ v, RealUnit C u v ∧ phaseLine C v (-1) x = y := by
  obtain ⟨z,hz,hn⟩ := scale_unit C (sub_ne_zero.mpr he)
  refine ⟨z • (x-y),⟨?_,?_,hn⟩,?_⟩
  · rw [map_smulₛₗ,hz,map_sub,hx.real,hy.real]
  · rw [map_smul,map_sub,hx.grade,hy.grade,← smul_sub,smul_comm]
  rw [hsmul,hsmul',hz,hsub,hsub',hsub',hx.swap hy,hx.unit,hy.unit] at hn
  have h : ((-1-1) * (z * (1-C.h x y))) * z = -1 := by linear_combination -hn
  rw [phaseLine_apply,hsmul',hz,hsub',hx.unit,smul_smul,h,neg_one_smul,neg_sub,add_sub_cancel]

variable [FiniteDimensional ℂ V]

theorem RealUnit.reflection (hx : RealUnit C u x) (hd : C.d = 1) (hu : conj u = u) :
    ∃ r : C.realGroup, r.val ∈ C.compactGroup ∧ ∀ v, r.val v = phaseLine C x (-1) v := by
  apply realize (phaseLine C x (-1))
  · intro v
    rw [phaseLine_J,hx.real,map_neg,map_one]
  · exact phaseLine_L hx.grade hu hd _
  exact phaseLine_iso hx.unit (by simp)

theorem RealUnit.rotate (hx : RealUnit C u x) (hy : RealUnit C u y) (hd : C.d = 1)
    (hu : conj u = u) : ∃ k : C.realGroup, k.val ∈ C.compactGroup ∧ k.val x = y := by
  by_cases he : x = y
  · exact ⟨1,C.compactGroup.one_mem,he⟩
  obtain ⟨v,hv,h⟩ := hx.bisector hy he
  obtain ⟨k,hk,h'⟩ := hv.reflection hd hu
  exact ⟨k,hk,(h' _).trans h⟩

theorem RealUnit.remove (hx : RealUnit C u x) (a : C.realGroup) (ha : a.val ∈ C.compactGroup)
    (hd : C.d = 1) (hu : conj u = u) (hm : shift a x = 0) :
    ∃ r : C.realGroup, r.val ∈ C.compactGroup ∧ (∀ v, r.val v = phaseLine C x (-1) v) ∧
      LinearMap.ker (shift (r*a)) < LinearMap.ker (shift a) := by
  obtain ⟨r,hr,h⟩ := hx.reflection hd hu
  refine ⟨r,hr,h,smaller a ha r ?_ (unit_ne hx.unit) hm ?_⟩
  · intro v
    rw [LinearEquiv.coe_toLinearMap,h]
    exact phase_corrects a hm (-1) v
  rw [h,phaseLine_self hx.unit,neg_one_smul]

omit [FiniteDimensional ℂ V] in
theorem commute_reflection (k : C.realGroup) (hk : k.val ∈ C.compactGroup) (h : k.val x = y)
    (r s : C.realGroup) (hr : ∀ v, r.val v = phaseLine C x (-1) v)
    (hs : ∀ v, s.val v = phaseLine C y (-1) v) : k*r = s*k := by
  refine Subtype.ext (LinearEquiv.ext fun v ↦ ?_)
  change k.val (r.val v) = s.val (k.val v)
  rw [hr,hs,phaseLine_apply,phaseLine_apply,← h,preserves k hk,map_add,map_smul]

end Inactive
end BMSZ.Analysis.Symplectic.Two
