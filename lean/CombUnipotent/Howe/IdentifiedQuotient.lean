import CombUnipotent.Howe.VacuumAction
import CombUnipotent.AC.HCIrreducible
import CombUnipotent.AC.HCQuotient
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Actions on an identified quotient

A prescribed surjective linear map with invariant kernel has a
unique compatible algebraic action on its codomain.
-/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V G X Y U : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup U] [Module ℂ U] {Q : ClassicalSpace V} {s : Cover G Q}

variable (M : HC s X) (e : X ≃ₗ[ℂ] Y)

def changeLie : Q.g →ₗ[ℂ] End ℂ Y := e.conj.toLinearMap.comp M.D

theorem changeLie_apply (a : Q.g) (x : X) :
    M.changeLie e a (e x) = e (M.D a x) := by
  change e (M.D a (e.symm (e x))) = _
  rw [e.symm_apply_apply]

def changeSpace : HC s Y where
  K := transferAction e M.K
  D := M.changeLie e
  lie a b := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    change M.changeLie e (bracket a b) (e x) =
      M.changeLie e a (M.changeLie e b (e x)) - M.changeLie e b (M.changeLie e a (e x))
    simp only [changeLie_apply,M.lie,LinearMap.sub_apply,map_sub]
    rfl
  cov g a y := by
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [transfer_apply,changeLie_apply,transfer_apply,changeLie_apply,M.cov]
  reg := M.reg.transfer e
  diff a := by
    obtain ⟨c,hc,hv,hm,hd⟩ := M.diff a
    refine ⟨c,hc,hv,hm,fun y f ↦ ?_⟩
    obtain ⟨x,rfl⟩ := e.surjective y
    simp only [transfer_apply,changeLie_apply]
    exact hd x (f.comp e.toLinearMap)

theorem change_respects : M.Respects (M.changeSpace e) e.toLinearMap :=
  ⟨fun g x ↦ (transfer_apply e M.K g x).symm,fun a x ↦ (M.changeLie_apply e a x).symm⟩

theorem unique_image {f : X →ₗ[ℂ] Y} (hf : Function.Surjective f)
    {N R : HC s Y} (hn : M.Respects N f) (hr : M.Respects R f) : N = R := by
  have hk : N.K = R.K := by
    apply MonoidHom.ext
    intro g
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := hf y
    exact (hn.compact g x).symm.trans (hr.compact g x)
  have hd : N.D = R.D := by
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := hf y
    exact (hn.lie a x).symm.trans (hr.lie a x)
  cases N
  cases R
  cases hk
  cases hd
  rfl

theorem image_action (f : X →ₗ[ℂ] Y) (hf : Function.Surjective f) (hk : M.Invariant f.ker) :
    ∃! N : HC s Y, M.Respects N f := by
  let T := quotient hk
  let w := f.quotKerEquivOfSurjective hf
  have h : M.Respects (T.changeSpace w) f :=
    (T.change_respects w).comp (projection hk)
  exact ⟨_,h,fun _ hn ↦ M.unique_image hf hn h⟩

end BMSZ.AC.HC
