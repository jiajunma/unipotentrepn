import CombUnipotent.Orbit.Eigenflag.NegateIncidence
import CombUnipotent.Orbit.Eigenflag.PencilBranch

/-! # Reversing the matrix velocity while keeping the scalar -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool}

variable {k j : ℕ} {Q : Submodule ℂ V}
  {H F : Module.End ℂ V} {x y : V}

omit [FiniteDimensional ℂ V] in
theorem admissible.neg (h : admissible C T xs k P) : admissible C (-T) xs k P := by
  refine ⟨h.1,h.2.1,fun x hx ↦ ?_,fun i ↦ ?_⟩
  · rw [mem_ker,LinearMap.neg_apply,mem_ker.mp (h.2.2.1 hx),neg_zero]
  · rw [residual_neg]
    exact h.2.2.2 i

/-- Reversing the matrix direction preserves membership of
the scalar pencil in the projected image. -/
theorem negative_pencil_in_image (ht : T ∈ C.g)
    (hP : admissible C T xs k P) (hh : parameter_direction C P H) (a : ℂ) :
    a • ((-⟨H,hh.1⟩,1) : C.g × ℂ) ∈ incidence_image C T xs k := by
  obtain ⟨Q,hQ⟩ := (incidence_pencil (C.g.neg_mem ht) hP.neg hh a).negate
  refine ⟨Q,?_⟩
  change incidence C xs k (T + a • -H) (a • (1 : ℂ)) Q
  rw [smul_eq_mul,mul_one,smul_neg]
  rw [neg_add,neg_neg] at hQ
  exact hQ

end BMSZ.Orbit.Eigenflag
