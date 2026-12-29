import CombUnipotent.Howe.MixedKernel
import CombUnipotent.Howe.Mixed
import Mathlib.LinearAlgebra.Projection

/-!
# The corrected phases in the classical Howe space

Take the coherent parameter in the creation space and evaluate the
output on the polarization. The two compact groups preserve both
summands and the trace pairing. Their mixed lifts commute.
-/

noncomputable section
namespace BMSZ.ClassicalSpace
open Module BMSZ.Howe Complex

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W) (hd : C.IsHoweDual D)

def phases : Split (V →ₗ[ℂ] W) where
  pos := (C.creation D).projection (C.polarization D) (C.isCompl_polarization_creation D hd).symm
  neg := (C.polarization D).projection (C.creation D) (C.isCompl_polarization_creation D hd)
  sum := Submodule.projection_add_projection_eq_self (C.isCompl_polarization_creation D hd).symm
  project x := Submodule.projection_apply_of_mem_left _ (Submodule.projection_apply_mem _ _)

theorem phases_pos (x : V →ₗ[ℂ] W) :
    C.homL D ((C.phases D hd).pos x) = I • (C.phases D hd).pos x :=
  (C.mem_creation_iff_eigen D _).mp (Submodule.projection_apply_mem _ x)

theorem phases_neg (x : V →ₗ[ℂ] W) :
    C.homL D ((C.phases D hd).neg x) = -I • (C.phases D hd).neg x :=
  (C.mem_polarization_iff_eigen D _).mp (Submodule.projection_apply_mem _ x)

theorem phases_neg_eq (x : V →ₗ[ℂ] W) :
    (C.phases D hd).neg x = x ↔ x ∈ C.polarization D :=
  Submodule.projection_eq_self_iff _ _

theorem phases_stable {G : Set (End ℂ (V →ₗ[ℂ] W))} (h : Centralizes G (C.homL D)) :
    (C.phases D hd).Stable G := by
  let P := C.phases D hd
  have hp (g) (hg : g ∈ G) (x : V →ₗ[ℂ] W) : P.pos (g (P.pos x)) = g (P.pos x) := by
    apply Submodule.projection_apply_of_mem_left
    rw [C.mem_creation_iff_eigen, h g hg, C.phases_pos, map_smul]
  have hn (g) (hg : g ∈ G) (x : V →ₗ[ℂ] W) : P.pos (g (P.neg x)) = 0 := by
    apply (Submodule.projection_apply_eq_zero_iff _).mpr
    rw [C.mem_polarization_iff_eigen, h g hg, C.phases_neg, map_smul]
  have hx : Centralizes G P.pos := by
    intro g hg x
    calc
      _ = P.pos (g (P.pos x + P.neg x)) := by rw [P.sum]
      _ = _ := by rw [map_add, map_add, hp g hg, hn g hg, add_zero]
  refine ⟨hx, fun g hg x ↦ ?_⟩
  change P.neg (g x) = g (P.neg x)
  apply add_left_cancel (a := P.pos (g x))
  rw [P.sum, hx g hg, ← map_add, P.sum]

variable [FiniteDimensional ℂ V]

theorem phases_paired : (C.phases D hd).Paired (C.howeSpace D hd) :=
  ⟨fun x y ↦ C.homB_zero_of_eigen D I I_mul_I _ _ (C.phases_pos D hd x) (C.phases_pos D hd y),
   fun x y ↦ C.homB_zero_of_eigen D (-I) (by simp) _ _
    (C.phases_neg D hd x) (C.phases_neg D hd y)⟩

theorem phases_pre : (C.phases D hd).Symmetry (C.howeSpace D hd) (C.preHowe W) := by
  refine ⟨C.phases_paired D hd, C.phases_stable D hd ?_, pre_preserves C D hd⟩
  rintro _ ⟨k, rfl⟩ f
  exact C.homL_howeAction D ⟨k.prop.1.1, k.prop.2⟩ D.complexK.one_mem f

theorem phases_post : (C.phases D hd).Symmetry (C.howeSpace D hd) (D.postHowe V) := by
  refine ⟨C.phases_paired D hd, C.phases_stable D hd ?_, post_preserves C D hd⟩
  rintro _ ⟨k, rfl⟩ f
  exact C.homL_howeAction D C.complexK.one_mem ⟨k.prop.1.1, k.prop.2⟩ f

theorem phases_commute [FiniteDimensional ℂ W] {i : ℕ}
    {T U : End ℂ ((C.phases D hd).Grade i)}
    (ht : (C.phases D hd).MixedLift (C.howeSpace D hd) (C.preHowe W) T)
    (hu : (C.phases D hd).MixedLift (C.howeSpace D hd) (D.postHowe V) U) :
    T.comp U = U.comp T := by
  apply Split.MixedLift.commute (C.phases_paired D hd) ht hu
  intro A B ha hb hA hB x
  apply mixed_commute hd ha hb _ _ _ (C.phases_pos D hd x)
  · intro f _
    simpa only [hA] using C.phases_pos D hd (A f)
  · intro f _
    simpa only [hB] using C.phases_pos D hd (B f)

end BMSZ.ClassicalSpace
