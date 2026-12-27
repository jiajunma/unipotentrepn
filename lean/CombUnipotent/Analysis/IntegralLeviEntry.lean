import CombUnipotent.Analysis.IntegralLeviFrame

/-! # Extraction of primitive coordinates at both ends of the strings -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Graded
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}


open SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

open StringSpace OrthogonalFamily

open scoped Classical
variable {l : ℕ} {A : StringFamily C l} {k : Kind}

namespace Frame
variable (H : Frame A)
omit [FiniteDimensional ℂ V]

def entry (i : Fin l) : V →ₗ[ℂ] (A.M i).V where
  toFun x := H.e.symm x i 0
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def incl (i : Fin l) : (A.M i).V →ₗ[ℂ] V :=
  H.e.toLinearMap ∘ₗ LinearMap.single ℂ A.row i ∘ₗ slot 0

theorem incl_apply (i : Fin l) (v : (A.M i).V) :
    H.incl i v = H.e (unitRow A i v) := rfl

theorem include_entry (i : Fin l) (v : (A.M i).V) :
    H.entry i (H.incl i v) = v := by
  change H.e.symm (H.e (unitRow A i v)) i 0 = _
  rw [H.e.symm_apply_apply,unitRow_at]

theorem include_pow (i : Fin l) (v : (A.M i).V) :
    (H.X^i.val) (H.e (A.bottom i v)) = H.incl i v := by
  rw [H.push_pow,StringFamily.X,StringFamily.bottom,comp_apply,LinearMap.single_apply,
    pow_single,ends]
  rfl

theorem include_zero (i : Fin l) (v : (A.M i).V) : H.X (H.incl i v) = 0 := by
  rw [incl_apply,H.push,unitRow,StringFamily.X,sum_single,StringSpace.first,
    Pi.single_zero,map_zero]

theorem include_grade (i : Fin l) (v : (A.M i).V) :
    C.S (H.incl i v) = H.incl i ((A.M i).space.S v) := by
  rw [incl_apply,H.grade,incl_apply,grading,unitRow,sum_single]
  congr 2
  ext j
  by_cases h : j = 0
  · subst j
    simp [diag_eval,slot]
  simp [diag_eval,slot,h]

theorem entry_grade (i : Fin l) (v : V) :
    H.entry i (C.S v) = (A.M i).space.S (H.entry i v) := by
  obtain ⟨v,rfl⟩ := H.e.surjective v
  rw [H.grade]
  change H.e.symm (H.e (grading A v)) i 0 = (A.M i).space.S (H.e.symm (H.e v) i 0)
  simp [grading,OrthogonalFamily.sum_apply,diag_eval]

theorem entry_zero {v : V} (hx : H.X v = 0) (i : Fin l) (hv : v ∈ range (H.X^i.val)) :
    H.entry i v = 0 ↔ v ∈ range (H.X^(i.val+1)) := by
  obtain ⟨u,rfl⟩ := hv
  obtain ⟨u,rfl⟩ := H.e.surjective u
  rw [H.push_pow] at hx ⊢
  rw [H.push,map_eq_zero_iff _ H.e.injective] at hx
  change H.e.symm (H.e ((A.X^i.val) u)) i 0 = 0 ↔ _
  rw [H.e.symm_apply_apply,row_next A hx i ⟨u,rfl⟩]
  constructor
  · rintro ⟨w,h⟩
    exact ⟨H.e w,(H.push_pow _ _).trans (congrArg H.e h)⟩
  rintro ⟨w,h⟩
  obtain ⟨w,rfl⟩ := H.e.surjective w
  rw [H.push_pow] at h
  exact ⟨w,H.e.injective h⟩

theorem entry_lower {v : V} (hx : H.X v = 0) (i : Fin l) (hv : v ∈ range (H.X^i.val)) :
    v - H.incl i (H.entry i v) ∈ range (H.X^(i.val+1)) := by
  apply (H.entry_zero (by rw [map_sub,hx,H.include_zero,sub_zero]) i
    (Submodule.sub_mem _ hv ⟨_,H.include_pow _ _⟩)).mp
  rw [map_sub,H.include_entry,sub_self]

end Frame

end BMSZ.ClassicalSpace.PolarOrbit.Graded
