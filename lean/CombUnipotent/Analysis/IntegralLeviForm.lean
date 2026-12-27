import CombUnipotent.Analysis.IntegralLeviEntry

/-! # Primitive forms and the projected action of the complex centralizer -/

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

theorem corner (i : Fin l) (v w : (A.M i).V) :
    C.B (H.incl i v) (H.e (A.bottom i w)) =
      (-1:ℂ)^(i.val/2) * (A.M i).space.B v w := by
  rw [H.incl_apply,H.form,A.family.form,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [unitRow,StringFamily.bottom,comp_apply,LinearMap.single_apply,
      Pi.single_eq_same,Pi.single_eq_same]
    change pairing (A.M i).space i.val (slot 0 v) (slot (Fin.last i.val) w) = _
    rw [StringSpace.pairing_apply,Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
    · simp [slot,weight]
    intro j _ hj
    simp [slot,hj]
  intro j _ hj
  simp [unitRow,Pi.single_eq_of_ne hj]

theorem left_form (i : Fin l) {v w : V} (hv : (H.X^(i.val+1)) v = 0)
    (hw : (H.X^(i.val+1)) w = 0) :
    C.B ((H.X^i.val) v) w = C.B (H.incl i (H.entry i ((H.X^i.val) v))) w := by
  rw [pow_succ',mul_apply_eq_comp] at hv
  obtain ⟨z,hz⟩ := H.entry_lower hv i ⟨v,rfl⟩
  apply sub_eq_zero.mp
  rw [← LinearMap.sub_apply,← map_sub,← hz,skew_pow H.mem.1,hw,map_zero,mul_zero]

theorem pair_form (i : Fin l) {v w : V} (hv : (H.X^(i.val+1)) v = 0)
    (hw : (H.X^(i.val+1)) w = 0) :
    C.B ((H.X^i.val) v) w = (-1:ℂ)^(i.val/2) *
      (A.M i).space.B (H.entry i ((H.X^i.val) v)) (H.entry i ((H.X^i.val) w)) := by
  let z := H.entry i ((H.X^i.val) v)
  let p := H.e (A.bottom i z)
  have hp : (H.X^(i.val+1)) p = 0 := by
    rw [pow_succ',mul_apply_eq_comp,H.include_pow,H.include_zero]
  rw [H.left_form i hv hw,← H.corner,← H.include_pow,skew_pow H.mem.1,skew_pow H.mem.1,
    H.include_pow,C.B_swap ((H.X^i.val) w) _,C.B_swap (H.incl i (H.entry i ((H.X^i.val) w))) _,H.left_form i hw hp]

def partMap (g : V ≃ₗ[ℂ] V) (i : Fin l) : Module.End ℂ (A.M i).V :=
  H.entry i ∘ₗ g.toLinearMap ∘ₗ H.incl i

theorem part_form (hg : g ∈ C.complexK) (u : Central C H.X g)
    (i : Fin l) (v w : (A.M i).V) :
    (A.M i).space.B (H.partMap g i v) (H.partMap g i w) = (A.M i).space.B v w := by
  have h (x : (A.M i).V) : (H.X^(i.val+1)) (g (H.e (A.bottom i x))) = 0 := by
    rw [u.power,pow_succ',mul_apply_eq_comp,H.include_pow,H.include_zero,map_zero]
  have he := H.pair_form i (h v) (h w)
  rw [u.power,u.power,H.include_pow,H.include_pow,(C.mem_complexK.mp hg).1,
    H.corner] at he
  exact mul_left_cancel₀ (by simp) he.symm

theorem part_grade (u : Central C H.X g) (i : Fin l) (v : (A.M i).V) :
    (A.M i).space.S (H.partMap g i v) = H.partMap g i ((A.M i).space.S v) := by
  change (A.M i).space.S (H.entry i (g (H.incl i v))) =
    H.entry i (g (H.incl i ((A.M i).space.S v)))
  rw [← H.entry_grade,u.grade,H.include_grade]

end Frame

end BMSZ.ClassicalSpace.PolarOrbit.Graded
