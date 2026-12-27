import CombUnipotent.Analysis.IntegralMarkOrbitEndpoints

/-! # Transport to the specified real form and both graded kernel quotients -/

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

variable {l : ℕ} (A : StringFamily C l)

structure Frame where
  e : A.module ≃ₗ[ℂ] V
  grade : ∀ v, C.S (e v) = e (grading A v)
  form : ∀ v w, C.B (e v) (e w) = A.family.space.B v w

theorem frame (hs : sig (A.element.read l) = C.gradingSignature) : Nonempty (Frame A) := by
  have he := (grading_size A).trans hs
  obtain ⟨i,hi,hb,hg⟩ := isometry_to A.family.space.B A.family.space.nondegenerate.1
    (fun _ _ ↦ A.family.space.B_swap _ _) (grading_sq A) (grading_form A) (D := C) he
  obtain ⟨e,_⟩ := linear_iso (grading_sq A) C.S_sq he
  exact ⟨⟨LinearEquiv.ofInjectiveOfFinrankEq i hi e.finrank_eq,hg,hb⟩⟩

namespace Frame
variable {A} (H : Frame A)

def X := H.e.conj A.X

omit [FiniteDimensional ℂ V]

theorem push (v : A.module) : H.X (H.e v) = H.e (A.X v) := by
  change H.e (A.X (H.e.symm (H.e v))) = _
  rw [H.e.symm_apply_apply]

theorem push_pow (n : ℕ) (v : A.module) :
    (H.X^n) (H.e v) = H.e ((A.X^n) v) :=
  HalfFlag.intertwine_pow (f := H.e.toLinearMap) H.push n v

theorem mem : H.X ∈ C.p := by
  constructor
  · intro v w
    obtain ⟨v,rfl⟩ := H.e.surjective v
    obtain ⟨w,rfl⟩ := H.e.surjective w
    rw [H.push,H.push,H.form,H.form]
    exact A.element.skew v w
  intro v
  obtain ⟨v,rfl⟩ := H.e.surjective v
  rw [H.push,H.grade,H.grade,H.push,grading_move,map_neg]

theorem power : H.X ^ l = 0 := by
  ext v
  obtain ⟨v,rfl⟩ := H.e.surjective v
  rw [H.push_pow,A.nilpotent,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]

theorem at_end (v : A.module) (n : ℕ) (a : ℂ) :
    H.e v ∈ C.kernelEnd H.X n a ↔
      A.X v = 0 ∧ grading A v = a • v ∧ v ∈ range (A.X^n) := by
  rw [C.mem_kernelEnd,H.push,H.grade,← map_smul,map_eq_zero_iff _ H.e.injective,
    H.e.injective.eq_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨w,rfl⟩ := H.e.surjective w
    exact ⟨_,H.e.injective ((H.push_pow n w).symm.trans hw)⟩
  rintro ⟨w,rfl⟩
  exact ⟨_,H.push_pow n w⟩

theorem read_grade (v : A.module) (h : grading A v = a • v) (i : Fin l) :
    v i 0 ∈ (A.M i).space.S.eigenspace a := by
  have hh := congrFun (congrFun h i) 0
  rw [Module.End.mem_eigenspace_iff]
  simpa [grading,OrthogonalFamily.sum_apply,diag_eval] using hh

def read (i : Fin l) (a : ℂ) :
    C.kernelEnd H.X i.val a →ₗ[ℂ] (A.M i).space.S.eigenspace a where
  toFun v := ⟨H.e.symm v.val i 0,read_grade (H.e.symm v.val)
    (((H.at_end _ _ _).mp (by rw [H.e.apply_symm_apply]; exact v.prop)).2.1) i⟩
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)

theorem read_surj (i : Fin l) (a : ℂ) : Function.Surjective (H.read i a) := by
  intro v
  refine ⟨⟨H.e (unitRow A i v), (H.at_end _ _ _).mpr
    (unitRow_mem A i v (Module.End.mem_eigenspace_iff.mp v.prop))⟩,Subtype.ext ?_⟩
  change H.e.symm (H.e (unitRow A i v)) i 0 = _
  rw [H.e.symm_apply_apply,unitRow_at]

theorem read_ker (i : Fin l) (a : ℂ) :
    ker (H.read i a) =
      (C.kernelEnd H.X (i.val+1) a).comap (C.kernelEnd H.X i.val a).subtype := by
  ext v
  obtain ⟨v,hv⟩ := v
  obtain ⟨v,rfl⟩ := H.e.surjective v
  rw [mem_ker,Subtype.ext_iff]
  change H.e.symm (H.e v) i 0 = 0 ↔ H.e v ∈ C.kernelEnd H.X (i.val+1) a
  obtain ⟨hx,hg,hr⟩ := (H.at_end _ _ _).mp hv
  rw [H.e.symm_apply_apply,H.at_end,row_next A hx i hr]
  exact ⟨fun h ↦ ⟨hx,hg,h⟩,fun h ↦ h.2.2⟩

theorem piece (i : Fin l) (a : ℂ) :
    finrank ℂ (C.kernelEndPiece H.X i.val a) = finrank ℂ ((A.M i).space.S.eigenspace a) := by
  unfold kernelEndPiece
  rw [← H.read_ker]
  exact ((H.read i a).quotKerEquivOfSurjective (H.read_surj i a)).finrank_eq

end Frame

end BMSZ.ClassicalSpace.PolarOrbit.Graded
