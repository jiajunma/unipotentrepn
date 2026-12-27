import CombUnipotent.Analysis.IntegralLeviForm

/-! # The split projection to the product of complex compact factors -/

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

def proj (hg : g ∈ C.complexK) (u : Central C H.X g) : Parts A := fun i ↦
  let e := LinearEquiv.ofInjectiveEndo (H.partMap g i)
    (show Function.Injective _ from by
      apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      apply (A.M i).space.nondegenerate.1
      intro y
      rw [← H.part_form hg u,hx,map_zero,LinearMap.zero_apply])
  ⟨e,(A.M i).space.mem_complexK.mpr ⟨H.part_form hg u i,H.part_grade u i⟩⟩

variable {H}

theorem proj_apply (hg : g ∈ C.complexK) (u : Central C H.X g)
    (i : Fin l) (v : (A.M i).V) :
    (H.proj hg u i).val v = H.entry i (g (H.incl i v)) := rfl

theorem proj_end (hg : g ∈ C.complexK) (u : Central C H.X g) (i : Fin l)
    {v : V} (hx : H.X v = 0) (hv : v ∈ range (H.X^i.val)) :
    H.entry i (g v) = (H.proj hg u i).val (H.entry i v) := by
  obtain ⟨w,hw⟩ := H.entry_lower hx i hv
  have h₁ := (H.entry_zero (v := g (v - H.incl i (H.entry i v)))
    (by rw [u.commute,map_sub,hx,H.include_zero,sub_zero,map_zero]) i
    ⟨g (H.X w),by rw [u.power,← mul_apply_eq_comp,← pow_succ,hw]⟩).mpr
    ⟨g w,(u.power _ _).trans (congrArg g hw)⟩
  rw [map_sub,map_sub,sub_eq_zero] at h₁
  exact h₁

variable (H)

theorem proj_block (r : Parts A) :
    H.proj (H.block_in r) (H.block_central r) = r := by
  funext i
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  rw [proj_apply,H.incl_apply,H.block_apply]
  change H.e.symm (H.e (A.action _ _)) i 0 = _
  rw [H.e.symm_apply_apply,StringFamily.apply,unitRow_at]

theorem block_entry (r : Parts A) (i : Fin l) (v : V) :
    H.entry i (H.block r v) = (r i).val (H.entry i v) := by
  obtain ⟨v,rfl⟩ := H.e.surjective v
  rw [H.block_apply]
  change H.e.symm (H.e (A.action _ _)) i 0 = (r i).val (H.e.symm (H.e v) i 0)
  rw [H.e.symm_apply_apply,H.e.symm_apply_apply,StringFamily.apply]

theorem block_one : H.block 1 = 1 := by
  ext v
  obtain ⟨v,rfl⟩ := H.e.surjective v
  rw [H.block_apply]
  rfl

theorem block_mul (r q : Parts A) : H.block (r*q) = H.block r * H.block q := by
  apply LinearEquiv.ext
  intro v
  obtain ⟨v,rfl⟩ := H.e.surjective v
  rw [mul_apply_eq_comp,H.block_apply,H.block_apply,H.block_apply]
  rfl

theorem block_inv (r : Parts A) : H.block r⁻¹ = (H.block r)⁻¹ := by
  apply mul_right_cancel (b := H.block r)
  rw [← H.block_mul,inv_mul_cancel,inv_mul_cancel,H.block_one]

end Frame

end BMSZ.ClassicalSpace.PolarOrbit.Graded
