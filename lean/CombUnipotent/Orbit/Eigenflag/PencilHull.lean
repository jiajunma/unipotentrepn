import CombUnipotent.Orbit.Eigenflag.IncidenceImage
import CombUnipotent.Orbit.Eigenflag.PencilIncidence

/-! # Every central flag has a pencil through the nonzero family -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


open MvPolynomial

variable {τ σ : Type}
  {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)} {d : Brackets V k ≃ₗ[ℂ] (σ → ℂ)}

variable {y : C.g × ℂ}

theorem punctured_meets_origin {σ : Type*} [Nonempty σ] {E : Type*}
    [AddCommGroup E] [Module ℂ E] (e : E ≃ₗ[ℂ] (σ → ℂ)) :
    meets_origin e {x | x ≠ 0} := by
  rintro P ⟨q,hq,hp⟩
  by_contra h
  obtain ⟨i⟩ := ‹Nonempty σ›
  have he : X i * q = 0 := by
    apply polynomial_ext e
    intro y
    rw [map_mul,aeval_X,map_zero]
    by_cases hy : y = 0
    · rw [hy,map_zero,Pi.zero_apply,zero_mul]
    · exact mul_eq_zero_of_right _ (by_contra fun hn ↦ h ⟨y,hy,hp y hn⟩)
  exact hq (by rw [eq_zero_of_ne_zero_of_mul_left_eq_zero (X_ne_zero i) he,map_zero])

/-- The noncentral part of the actual projected eigenflag family. -/
def punctured_image (C : ClassicalSpace V) (T : Module.End ℂ V) (xs : DualPart) (k : ℕ) :
    Set (C.g × ℂ) := {y | y ∈ incidence_image C T xs k ∧ y.2 ≠ 0}

theorem pencil_hull (ht : T ∈ C.g) {A : C.g}
    (hp : admissible C (T + A.val) xs k P) :
    in_hull b (punctured_image C T xs k) (A,0) := by
  obtain ⟨H,hh⟩ := parameter_exists hp.1
  let e := (LinearEquiv.funUnique Unit ℂ ℂ).symm
  let D : ℂ →ₗ[ℂ] (C.g × ℂ) := LinearMap.id.smulRight (⟨H,hh.1⟩,1)
  let F := fun a : ℂ ↦ ((A,0) : C.g × ℂ) + D a
  have hf : regular_vector e F := regular_vector.affine e _ D
  have hi (a : ℂ) (ha : a ∈ {z : ℂ | z ≠ 0}) : F a ∈ punctured_image C T xs k := by
    have he : F a = (A + a • (⟨H,hh.1⟩ : C.g),a) :=
      Prod.ext rfl (show 0 + a * 1 = a by simp)
    rw [he]
    refine ⟨⟨P,?_⟩,ha⟩
    change incidence C xs k (T + (A.val + a • H)) a P
    rw [← add_assoc]
    exact incidence_pencil (C.g.add_mem ht A.prop) hp hh a
  have hm := regular_vector.hull (u := b) hf (punctured_meets_origin e) hi
  simpa only [F,map_zero,add_zero] using hm

end BMSZ.Orbit.Eigenflag
