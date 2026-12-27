import CombUnipotent.Analysis.IntegralMarkCharacterReading

/-! # Determinant characters on the full complex compact group -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Characters
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}

open _root_.ILS
variable {p q r l : ℕ}

omit [FiniteDimensional ℂ V] in
theorem stable (hg : g ∈ C.complexK) (a : ℂ) : Stable g (C.S.eigenspace a) := by
  intro v hv
  rw [Module.End.mem_eigenspace_iff,(C.mem_complexK.mp hg).2,Module.End.mem_eigenspace_iff.mp hv,
    map_smul]

theorem detOn_mul {b : V ≃ₗ[ℂ] V} (hg : Stable g U) (hb : Stable b U) :
    detOn (g*b) U = detOn g U * detOn b U := by
  have hm : Stable (g*b) U := fun v hv ↦ hg (b v) (hb v hv)
  have hu : hm.auto.toLinearMap = hg.auto.toLinearMap.comp hb.auto.toLinearMap := rfl
  rw [hm.det,hg.det,hb.det,hu,LinearMap.det_comp]

variable {G : Type*} [Group G] (s : Cover G C)

def character (p q : ℕ) : G →* ℂ where
  toFun i := factor C (s.rep i) p q
  map_one' := by
    have h (a : ℂ) : gradeDet C 1 a = 1 := detOn_id (fun _ _ ↦ rfl)
    rw [map_one,factor,h,h,one_pow,one_pow,one_mul]
  map_mul' i j := by
    rw [map_mul,factor,factor,factor,gradeDet,gradeDet,
      detOn_mul (stable (s.compact i) 1) (stable (s.compact j) 1),
      detOn_mul (stable (s.compact i) (-1)) (stable (s.compact j) (-1)),mul_pow,mul_pow]
    exact mul_mul_mul_comm _ _ _ _

theorem factor_det (hg : g ∈ C.complexK) :
    factor C g 1 1 = LinearMap.det g.toLinearMap := by
  rw [factor,pow_one,pow_one,gradeDet,gradeDet,(stable hg 1).det,(stable hg (-1)).det,
    det_eq_det_restrict_mul_of_isCompl C.grading_isCompl (f := g.toLinearMap)
      (stable hg 1) (stable hg (-1))]
  rfl

theorem character_det (i : G) :
    character s 1 1 i = LinearMap.det (s.rep i).toLinearMap := factor_det (s.compact i)

end BMSZ.ClassicalSpace.PolarOrbit.Characters
