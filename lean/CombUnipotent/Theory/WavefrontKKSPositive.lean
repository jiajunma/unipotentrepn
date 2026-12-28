import CombUnipotent.Theory.WavefrontKKSInverse

/-! # Positivity of the chart weight at a full-rank parameter -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem kksAmbient_eval {x : Chart V} (hx : chart.symm x = X)
    (a b : orbitTangent C X) : kksAmbient C x a.val b.val = kirillov C X a b := by
  subst X
  exact kksAmbient_tangent _ _ _ _

theorem kksGram_basis (b : Basis ι ℝ E) {φ : E → Chart V} {x : E}
    (A : E ≃L[ℝ] orbitTangent C X) (hx : φ x = chart X)
    (ha : ∀ v, fderiv ℝ φ x v = (A v).val) :
    kksGram C b φ x = liouville C X (b.map A.toLinearEquiv) := by
  have he : LinearMap.BilinForm.toMatrix b (kksPullback C φ x) =
      LinearMap.BilinForm.toMatrix (b.map A.toLinearEquiv) (kirillov C X) := by
    ext i j
    rw [BilinForm.toMatrix_apply,BilinForm.toMatrix_apply,Basis.map_apply,Basis.map_apply]
    change kksAmbient C (φ x) (fderiv ℝ φ x (b i)) (fderiv ℝ φ x (b j)) = _
    rw [ha,ha,hx]
    exact kksAmbient_eval (chart.symm_apply_apply X) (A (b i)) (A (b j))
  rw [kksGram,he,liouville,finrank_eq_card_basis (b.map A.toLinearEquiv)]

theorem ParamDensity.pos_of_basis {b : Basis ι ℝ E} {φ : E → Chart V} {x : E} {w : ℝ}
    (h : ParamDensity C b φ x w) (hX : RealElement C X)
    (A : E ≃L[ℝ] orbitTangent C X) (hx : φ x = chart X)
    (ha : ∀ v, fderiv ℝ φ x v = (A v).val) : 0 < w := by
  rw [h.gram,kksGram_basis b A hx ha]
  exact liouville_pos hX _

end BMSZ.Theory.WavefrontRow.Incidence.Germs
