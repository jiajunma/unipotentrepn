import CombUnipotent.Cartans.RealMatrixGramIsometry
import CombUnipotent.Cartans.RealMatrixStandardCartan

/-! # Transporting a theta-stable abelian Lie algebra through a real isometry -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V W U : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
  [Module ℂ V] [Module ℂ W] [Module ℝ U]
  {C : ClassicalSpace V} {D : ClassicalSpace W}

namespace Isometry
variable (P : Isometry C D)

theorem pull_map (X : End ℂ W) (x : V) : P.map (P.map.symm.conj X x) = X (P.map x) := by
  rw [LinearEquiv.conj_apply_apply,P.map.apply_symm_apply,LinearEquiv.symm_symm]

theorem pull_theta (X : End ℂ W) :
    C.theta (P.map.symm.conj X) = P.map.symm.conj (D.theta X) := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ : ∃ y, C.L y = x :=
    ⟨C.d • C.L x,by rw [map_smul,C.L_sq,smul_smul,C.d_sq,one_smul]⟩
  apply P.map.injective
  rw [C.theta_L,P.L,pull_map,pull_map,P.L,D.theta_L]

def pull (F : Toral D U) : Toral C U where
  op u := P.map.symm.conj (F.op u)
  add u v := by rw [F.add,map_add]
  smul c u := by rw [F.smul,map_smul]
  skew u := by
    intro x y
    rw [← P.B,← P.B,P.pull_map,P.pull_map]
    exact F.skew u _ _
  real u := by
    intro x
    apply P.map.injective
    rw [P.J,pull_map,pull_map,P.J,F.real]
  abelian u v := by
    apply LinearMap.ext
    intro x
    apply P.map.injective
    rw [mul_apply_eq_comp,mul_apply_eq_comp]
    simp only [P.pull_map]
    exact DFunLike.congr_fun (F.abelian u v).eq (P.map x)
  stable u := by
    obtain ⟨v,hv⟩ := F.stable u
    exact ⟨v,(P.pull_theta _).trans (congrArg P.map.symm.conj hv)⟩

theorem pull_injective {F : Toral D U} (hf : Function.Injective F.op) :
    Function.Injective (P.pull F).op := P.map.symm.conj.injective.comp hf

theorem transfer_pull (X : End ℂ W) (g : V ≃ₗ[ℂ] V) :
    Commute (P.map.symm.conj X) g.toLinearMap ↔ Commute X (P.transfer g).toLinearMap := by
  constructor
  · intro h
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := P.map.surjective y
    change X (P.transfer g (P.map x)) = P.transfer g (X (P.map x))
    rw [P.transfer_map,← P.pull_map,← P.pull_map,P.transfer_map]
    exact congrArg P.map (DFunLike.congr_fun h.eq x)
  · intro h
    apply LinearMap.ext
    intro x
    apply P.map.injective
    change P.map (P.map.symm.conj X (g x)) = P.map (g (P.map.symm.conj X x))
    rw [← P.transfer_map,P.pull_map,P.pull_map,← P.transfer_map]
    exact DFunLike.congr_fun h.eq (P.map x)
end Isometry

end BMSZ.Counting.RealMatrix.Regular
