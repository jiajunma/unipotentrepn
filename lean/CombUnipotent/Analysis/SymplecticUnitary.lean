import CombUnipotent.Analysis.SymplecticCartan
import CombUnipotent.Analysis.SymplecticExistence

/-! # The actual compact group covers all orthogonal changes of symplectic frame -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Module Real Weights
open scoped InnerProductSpace

variable {l : ℕ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}

namespace Adapted

variable (F : Adapted C l) (U : Phase l ≃ₗᵢ[ℝ] Phase l)

def lift : V ≃ₗ[ℂ] V := (F.coordinates U).trans F.e

@[simp] theorem lift_vec (x : Phase l) : F.lift U (F.vec x) = F.vec (U x) := by
  rw [lift,LinearEquiv.trans_apply,F.value,vec]

theorem decompose (v : V) : ∃ x y, v = F.vec x + Complex.I • F.vec y := by
  obtain ⟨z,rfl⟩ := F.e.surjective v
  exact ⟨realPart z,imaginary z,by simp only [vec,← map_smul,← map_add,split]⟩

theorem lift_real (v : V) : C.J (F.lift U v) = F.lift U (C.J v) := by
  obtain ⟨x,y,rfl⟩ := F.decompose v
  simp only [map_add,map_smul,map_smulₛₗ,F.lift_vec,F.fixed]

theorem lift_orth (x y : Phase l) : C.h (F.vec (U x)) (F.vec (U y)) = C.h (F.vec x) (F.vec y) := by
  have him (v u : Phase l) : (C.h (F.vec v) (F.vec u)).im = 0 := by
    have h := C.B_J (C.L (F.vec v)) (F.vec u)
    rw [C.comm,F.fixed,F.fixed] at h
    have hi := congrArg Complex.im h
    rw [Complex.conj_im] at hi
    rw [ClassicalSpace.h,F.fixed]
    linarith
  apply Complex.ext
  · rw [← F.inner,U.inner_map_map,F.inner]
  · rw [him,him]

variable (hu : ∀ x, U (turn l x) = turn l (U x))
include hu

theorem lift_comm (v : V) : C.L (F.lift U v) = F.lift U (C.L v) := by
  have hk (x : Phase l) : C.L (F.lift U (F.vec x)) = F.lift U (C.L (F.vec x)) := by
    have e := F.lift_vec U (turn l x)
    rw [F.vec_turn,hu,F.vec_turn,map_neg] at e
    rw [F.lift_vec,neg_inj.mp e]
  obtain ⟨x,y,rfl⟩ := F.decompose v
  rw [map_add,map_smul,map_add,map_smul,hk,hk,map_add,map_smul,map_add,map_smul]

variable (hd : C.d = -1)
include hd

theorem lift_symplectic (x y : Phase l) :
    C.B (F.vec (U x)) (F.vec (U y)) = C.B (F.vec x) (F.vec y) := by
  have h (x y : Phase l) : C.B (F.vec x) (F.vec y) = C.h (F.vec (turn l x)) (F.vec y) := by
    rw [ClassicalSpace.h,F.fixed,F.vec_turn,map_neg,C.L_sq,hd,neg_one_smul,neg_neg]
  rw [h,← hu,F.lift_orth,← h]

theorem lift_compact : F.lift U ∈ C.compactGroup := by
  refine ⟨⟨?_,F.lift_real U⟩,F.lift_comm U hu⟩
  intro v u
  obtain ⟨x,y,rfl⟩ := F.decompose v
  obtain ⟨p,q,rfl⟩ := F.decompose u
  simp only [map_add,map_smul,F.lift_vec,LinearMap.add_apply,LinearMap.smul_apply,
    F.lift_symplectic U hu hd]

end Adapted
end BMSZ.Analysis.Symplectic
