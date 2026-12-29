import CombUnipotent.Howe.VacuumAction
import CombUnipotent.AC.ExactProjection

/-! # Conjugate the two actions before choosing any filtration -/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open ClassicalSpace ClassicalSpace.PolarOrbit

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  (M : HC s X) (e : X ≃ₗ[ℂ] Y)

/-- Change the space of a Harish-Chandra module by a linear equivalence. -/
def along : HC s Y where
  K := transferAction e M.K
  D := e.conj.toLinearMap.comp M.D
  lie a b := by
    change e.conj (M.D (bracket a b)) = e.conj (M.D a) * e.conj (M.D b) -
      e.conj (M.D b) * e.conj (M.D a)
    rw [M.lie,map_sub]
    exact congrArg₂ (· - ·) (e.conj_comp (M.D b) (M.D a)) (e.conj_comp (M.D a) (M.D b))
  cov g a y := by
    change transferAction e M.K g (e (M.D a (e.symm y))) =
      e (M.D _ (e.symm (transferAction e M.K g y)))
    rw [transfer_apply,M.cov]
    change _ = e (M.D _ (e.symm (e (M.K g (e.symm y)))))
    rw [e.symm_apply_apply]
  reg := M.reg.transfer e
  diff a := by
    obtain ⟨c,hc,hv,hd,ht⟩ := M.diff a
    exact ⟨c,hc,hv,hd,fun y f ↦ ht (e.symm y) (f.comp e.toLinearMap)⟩

theorem respects_along : Respects M (M.along e) e.toLinearMap where
  compact g x := (transfer_apply e M.K g x).symm
  lie a x := by
    change e (M.D a x) = e (M.D a (e.symm (e x)))
    rw [e.symm_apply_apply]

theorem length_along [FiniteDimensional ℂ V] (hl : M.FiniteLength) : (M.along e).FiniteLength :=
  let p : Projection M (M.along e) := ⟨e.toLinearMap,M.respects_along e,e.surjective⟩
  (p.length hl).2

end BMSZ.AC.HC
