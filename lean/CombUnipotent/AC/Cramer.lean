import CombUnipotent.AC.Coordinates
import CombUnipotent.AC.Basis
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Regular numerators for the coordinates of a constant fibre vector -/

noncomputable section
namespace BMSZ.AC.Evaluation
open Module Analysis.SectionTen.Moment ClassicalSpace ClassicalSpace.PolarOrbit
open CoverRing
open scoped Classical

variable {ι Y R : Type} [Fintype ι] [DecidableEq ι]
  [AddCommGroup Y] [Module ℂ Y] [CommRing R] [Algebra ℂ R]

theorem system (B : Basis ι ℂ Y) (M : Matrix ι ι R)
    (P : R →ₐ[ℂ] ℂ) (w : ι → Y)
    (he : ∀ i j, P (M i j) = B.coord i (w j))
    (hs : ∀ v : Y, ∃ c : ι → ℂ, ∑ j, c j • w j = v) :
    P M.det ≠ 0 := by
  rw [AlgHom.map_det]
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_surjective_iff_isUnit]
  intro y
  obtain ⟨v,hv⟩ := B.equivFun.surjective y
  obtain ⟨c,hc⟩ := hs v
  refine ⟨c,funext fun i ↦ ?_⟩
  rw [← hv,← hc]
  change ∑ j, P (M i j) * c j = B.coord i (∑ j, c j • w j)
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [he,map_smul,smul_eq_mul,mul_comm]

theorem coordinates (B : Basis ι ℂ Y) (M : Matrix ι ι R)
    (P : R →ₐ[ℂ] ℂ) (w : ι → Y)
    (he : ∀ i j, P (M i j) = B.coord i (w j)) (hd : P M.det ≠ 0) (v : Y) :
    ∑ j, (P (M.cramer (fun i ↦ algebraMap ℂ R (B.coord i v)) j) / P M.det) • w j = v := by
  let t (i) := algebraMap ℂ R (B.coord i v)
  have h : ∑ j, P (M.cramer t j) • w j = P M.det • v := by
    apply B.equivFun.injective
    ext i
    change B.coord i (∑ j, P (M.cramer t j) • w j) = B.coord i (P M.det • v)
    have hc := congrArg P (congrFun (Matrix.mulVec_cramer M t) i)
    change P (∑ j, M i j * M.cramer t j) = P (M.det * algebraMap ℂ R (B.coord i v)) at hc
    rw [map_sum,map_mul,AlgHom.commutes,Algebra.algebraMap_self_apply] at hc
    rw [map_sum,map_smul,smul_eq_mul,← hc]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul,he,map_smul,smul_eq_mul,mul_comm]
  simp_rw [div_eq_inv_mul,mul_smul]
  rw [← Finset.smul_sum,h,smul_smul,inv_mul_cancel₀ hd,one_smul]

namespace Action
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Group G]
  {Q : ClassicalSpace V} (s : Cover G Q)
  {A X : Type} [CommRing A] [Algebra ℂ A]
  [AddCommGroup X] [Module ℂ X] [Module A X] [IsScalarTower ℂ A X]
  (D : Action G A X)

/-- Cramer's rule for the lifted basis. Only the cover coordinates occur in
the numerators and the common denominator. -/
theorem ratios [Module.Finite A X] (hk : Rational s D.k)
    {a : A} {b : Fin (finrank ℂ (space D.z X)) → X}
    (hb : ∀ x : X, a • x ∈ Submodule.span A (Set.range b)) (v : space D.z X) :
    ∃ (d : ring s) (f : Fin (finrank ℂ (space D.z X)) → ring s),
    ∀ g, D.point g a ≠ 0 → atPoint s g d ≠ 0 ∧
      ∑ i, (atPoint s g (f i) / atPoint s g d) • D.value g (b i) = v := by
  let _ := Evaluation.finite D.z X
  let B := finBasis ℂ (space D.z X)
  let M : Matrix _ _ (ring s) := Matrix.of fun i j ↦
    (⟨_,CoverRing.rational s hk (b j) ((B.coord i).comp (out D.z X))⟩ : ring s)
  refine ⟨M.det,M.cramer (fun i ↦ algebraMap ℂ (ring s) (B.coord i v)),?_⟩
  intro g hg
  have he (i j) : atPoint s g (M i j) = B.coord i (D.value g (b j)) := rfl
  have hd := system B M (atPoint s g) _ he (D.frame_surj hb hg)
  exact ⟨hd,coordinates B M (atPoint s g) _ he hd v⟩

end Action
end BMSZ.AC.Evaluation
