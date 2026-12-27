import CombUnipotent.Analysis.IntegralMarkOrbitClassification
import CombUnipotent.Orbit.StringCentralizer

/-! # A graded string frame at any point, and its explicit Levi action -/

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


theorem frame_at (hr : Realizes C k) (hx : x ∈ C.p) (hn : IsNilpotent x) :
    ∃ (m : ℕ) (A : StringFamily C m) (H : Frame A), H.X = x := by
  obtain ⟨n,hn⟩ := hn
  have he := read_matrix C hn
  obtain ⟨A,ha⟩ := (typed hr hx he).family hr.row
  obtain ⟨H⟩ := frame A ((congrArg sig ha).trans (signature_eq hx ⟨_,hn⟩ he).symm)
  have h := (point_iff (H.fits ha) he).mp rfl
  obtain ⟨g,hg,hS,hB⟩ := isometry H.mem hx ⟨_,H.power⟩ ⟨_,hn⟩ h rfl rfl
  let F : Frame A := ⟨H.e.trans g,fun v ↦ (hS _).trans (congrArg g (H.grade v)),
    fun v w ↦ (hB _ _).trans (H.form v w)⟩
  refine ⟨_,A,F,LinearMap.ext fun v ↦ ?_⟩
  obtain ⟨v,rfl⟩ := F.e.surjective v
  rw [F.push]
  exact ((hg _).trans (congrArg g (H.push v))).symm

namespace Frame
variable (H : Frame A)
omit [FiniteDimensional ℂ V]

abbrev Parts (A : StringFamily C l) := ∀ i, (A.M i).space.complexK

def block (r : Parts A) : V ≃ₗ[ℂ] V :=
  (H.e.symm.trans (A.action (fun i ↦ (r i).val))).trans H.e

theorem block_apply (r : Parts A) (v : A.module) :
    H.block r (H.e v) = H.e (A.action (fun i ↦ (r i).val) v) := by
  simp only [block,LinearEquiv.trans_apply,H.e.symm_apply_apply]

theorem block_in (r : Parts A) : H.block r ∈ C.complexK := by
  have h (i : Fin l) := (A.M i).space.mem_complexK.mp (r i).prop
  refine C.mem_complexK.mpr ⟨?_,?_⟩
  · intro v w
    obtain ⟨v,rfl⟩ := H.e.surjective v
    obtain ⟨w,rfl⟩ := H.e.surjective w
    rw [H.block_apply,H.block_apply,H.form,H.form]
    exact A.isometry (g := fun i ↦ (r i).val) (fun i ↦ (h i).1) v w
  · intro v
    obtain ⟨v,rfl⟩ := H.e.surjective v
    rw [H.block_apply,H.grade,H.grade,H.block_apply]
    apply congrArg H.e
    funext i j
    change ((-1:ℂ)^j.val) • (A.M i).space.S ((r i).val (v i j)) =
      (r i).val (((-1:ℂ)^j.val) • (A.M i).space.S (v i j))
    rw [(h i).2,map_smul]

theorem block_central (r : Parts A) : Central C H.X (H.block r) := by
  refine ⟨(C.mem_complexK.mp (H.block_in r)).2,?_⟩
  intro v
  obtain ⟨v,rfl⟩ := H.e.surjective v
  rw [H.block_apply,H.push,H.push,H.block_apply,A.commutes]

end Frame

end BMSZ.ClassicalSpace.PolarOrbit.Graded
