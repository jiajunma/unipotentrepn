import CombUnipotent.Moment.HeadEnd

/-! # Each primitive grade has the dimension read from the signed diagram -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Signed
open ClassicalSpace SYD

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

namespace Homogeneous

variable {C : ClassicalSpace V} {T : Module.End ℂ V} {n : ℕ} {P : Submodule ℂ V}
  (h : Homogeneous C T n P)

theorem representative_grade {a : ℂ} {y : V} (hy : y ∈ C.kernelEnd T n a) (x : P)
    (hx : y - (T^n) x.val ∈ level T (n+1)) : x ∈ eigenspace h.involution a := by
  rw [mem_eigenspace_iff,← sub_eq_zero]
  apply h.unique_head
  have hh : C.S (y - (T^n) x.val) ∈ level T (n+1) := by
    refine ⟨?_,stable_image C h.odd _ hx.2⟩
    have hk := stable_kernel C h.odd 1 (x := y - (T^n) x.val)
    rw [pow_one] at hk
    exact hk hx.1
  rw [map_sub,mem_eigenspace_iff.mp hy.1.2] at hh
  rw [Submodule.coe_sub,map_sub,h.intertwine,Submodule.coe_smul_of_tower,map_smul]
  have hc := (level T (n+1)).sub_mem ((level T (n+1)).smul_mem a hx) hh
  rwa [smul_sub,sub_sub_sub_cancel_left] at hc

theorem toPiece_surjective (a : ℂ) : Function.Surjective (h.toPiece a) := by
  intro z
  obtain ⟨y,rfl⟩ := (Submodule.mkQ_surjective _ z)
  obtain ⟨x,hx⟩ := h.representative (y := y.val) ⟨y.prop.1.1,y.prop.2⟩
  let v : eigenspace h.involution a := ⟨x,h.representative_grade y.prop x hx⟩
  refine ⟨v,?_⟩
  symm
  let Q := (C.kernelEnd T (n+1) a).comap (C.kernelEnd T n a).subtype
  change Q.mkQ y = Q.mkQ (h.toEnd a v)
  rw [← sub_eq_zero,← map_sub,← mem_ker,Submodule.ker_mkQ]
  change y.val - (T^n) x.val ∈ C.kernelEnd T (n+1) a
  have hg := (C.kernelEnd T n a).sub_mem y.prop (h.at_end_grade a v)
  exact ⟨hg.1,hx.2⟩

def gradeEquiv (a : ℂ) : eigenspace h.involution a ≃ₗ[ℂ] C.kernelEndPiece T n a :=
  LinearEquiv.ofBijective (h.toPiece a) ⟨h.toPiece_injective a,h.toPiece_surjective a⟩

theorem dimensions [FiniteDimensional ℂ V] :
    (h.space.dim 1,h.space.dim (-1)) = pair C T n :=
  Prod.ext (h.gradeEquiv 1).finrank_eq (h.gradeEquiv (-1)).finrank_eq

end Homogeneous

end Signed

end BMSZ.Moment
