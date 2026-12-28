import CombUnipotent.Theory.WavefrontBoundaryDet

/-! # The Kirillov density under an endomorphism of the tangent space -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℝ}

theorem frameMatrix_det_comp (hd : finrank ℝ (orbitTangent C X) = Fintype.card ι)
    (v : ι → orbitTangent C X) (L : Module.End ℝ (orbitTangent C X)) :
    (frameMatrix (L ∘ v)).det = (frameMatrix v).det * LinearMap.det L ^ 2 := by
  let e : Fin (finrank ℝ (orbitTangent C X)) ≃ ι :=
    Fintype.equivOfCardEq ((Fintype.card_fin _).trans hd)
  let d := (Module.finBasis ℝ (orbitTangent C X)).reindex e
  let A := d.constr ℝ v
  have h₁ : frameMatrix v = BilinForm.toMatrix d ((kirillov C X).comp A A) := by
    ext i j
    rw [BilinForm.toMatrix_apply,BilinForm.comp_apply]
    simp only [A,Basis.constr_basis]
    rfl
  have h₂ : frameMatrix (L ∘ v) =
      BilinForm.toMatrix d ((kirillov C X).comp (L.comp A) (L.comp A)) := by
    ext i j
    rw [BilinForm.toMatrix_apply,BilinForm.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply]
    simp only [A,Basis.constr_basis]
    rfl
  rw [h₁,h₂,BilinForm.toMatrix_comp d d,BilinForm.toMatrix_comp d d]
  simp only [Matrix.det_mul,Matrix.det_transpose,LinearMap.det_toMatrix,
    LinearMap.det_comp]
  ring

theorem frameDensity_comp (hd : finrank ℝ (orbitTangent C X) = Fintype.card ι)
    (v : ι → orbitTangent C X) (L : Module.End ℝ (orbitTangent C X)) :
    frameDensity (L ∘ v) = |LinearMap.det L| * frameDensity v := by
  rw [frameDensity,frameMatrix_det_comp hd v L,abs_mul,abs_pow,
    Real.sqrt_mul (abs_nonneg _),Real.sqrt_sq (abs_nonneg _),frameDensity]
  ring

end BMSZ.Theory.WavefrontRow.Incidence.Germs
