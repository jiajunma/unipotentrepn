import CombUnipotent.Unitary.PrimitiveEquivalence
import CombUnipotent.Unitary.TensorLift

/-! # The relative operator of two nonsingular Hermitian forms -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : Hermitian V} {R : Hermitian W} {T : Module.End ℂ V} {N : Module.End ℂ W}

namespace Isometry
open Hermitian

variable {f : V ≃ₗ[ℂ] W} {L : Module.End ℂ V}

theorem ext_left (h : Regular Q) {x x' : V} (he : ∀ y, Q.B x y = Q.B x' y) :
    x = x' := by
  apply sub_eq_zero.mp
  refine h _ fun y ↦ ?_
  change Q.left y (x-x') = 0
  rw [map_sub]
  exact sub_eq_zero.mpr (he y)

def Compares (Q : Hermitian V) (R : Hermitian W) (f : V ≃ₗ[ℂ] W)
    (L : Module.End ℂ V) : Prop := ∀ x y, Q.B (L x) y = R.B (f x) (f y)

theorem compares [FiniteDimensional ℂ V] (X : Adjoint Q T) (R : Hermitian W)
    (f : V ≃ₗ[ℂ] W) : ∃ L, Compares Q R f L := by
  let b := Module.finBasis ℂ V
  obtain ⟨w,hw⟩ := Moment.dual_frame Q X b
  let L := ∑ i, ((R.left (f (b i))).comp f.toLinearMap).smulRight (w i)
  refine ⟨L,fun x y ↦ ?_⟩
  let l : V →ₗ⋆[ℂ] ℂ :=
    ⟨⟨Q.B (L x),fun _ _ ↦ Q.add_right _ _ _⟩,fun _ _ ↦ Q.smul_right _ _ _⟩
  let r : V →ₗ⋆[ℂ] ℂ :=
    ⟨⟨fun y ↦ R.B (f x) (f y),fun _ _ ↦ by rw [map_add,R.add_right]⟩,
      fun c z ↦ by
        change R.B (f x) (f (c • z)) = conj c * R.B (f x) (f z)
        rw [map_smul,R.smul_right]⟩
  suffices l = r from DFunLike.congr_fun this y
  apply b.ext
  intro j
  change Q.left (b j) (L x) = R.B (f x) (f (b j))
  unfold L
  rw [LinearMap.sum_apply,map_sum,
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [smulRight_apply,Hermitian.left,hw]
  intro i _ h
  simp [smulRight_apply,Hermitian.left,hw,Ne.symm h]

theorem Compares.adjoint (h : Compares Q R f L) (X : Adjoint Q T) : Adjoint Q L :=
  ⟨X.nonsingular,fun x y ↦ by rw [h x y,← Q.herm (L y),h y x,R.herm]⟩

theorem Compares.injective (h : Compares Q R f L) (Y : Adjoint R N) :
    Function.Injective L := by
  intro x y he
  apply f.injective
  apply ext_left Y.nonsingular
  intro z
  obtain ⟨z,rfl⟩ := f.surjective z
  rw [← h,← h,he]

theorem Compares.commute (h : Compares Q R f L) (X : Adjoint Q T) (Y : Adjoint R N)
    (hf : ∀ x, N (f x) = f (T x)) (x) : T (L x) = L (T x) := by
  apply ext_left X.nonsingular
  intro y
  rw [X.adj,h,h,← hf,← hf,Y.adj]

end Isometry

end BMSZ.TypeA.Induction
