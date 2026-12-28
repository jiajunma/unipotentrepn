import CombUnipotent.Theory.WavefrontExponentialOrbit

/-! # The orbital Gram determinant as the pullback of an ambient bilinear form -/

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

def kksAmbient (C : ClassicalSpace V) (x : Chart V) : LinearMap.BilinForm ℝ (Chart V) :=
  let A := (orbitTangent C (chart.symm x)).orthogonalProjectionOnto.toLinearMap
  (kirillov C (chart.symm x)).comp A A

theorem kksAmbient_tangent (C : ClassicalSpace V) (x : Chart V)
    (a b : orbitTangent C (chart.symm x)) :
    kksAmbient C x a.val b.val = kirillov C (chart.symm x) a b := by
  change kirillov C (chart.symm x)
    ((orbitTangent C (chart.symm x)).orthogonalProjectionOnto a.val)
    ((orbitTangent C (chart.symm x)).orthogonalProjectionOnto b.val) = _
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

def kksPullback (C : ClassicalSpace V) (φ : E → Chart V) (x : E) : LinearMap.BilinForm ℝ E :=
  let A := (fderiv ℝ φ x).toLinearMap
  (kksAmbient C (φ x)).comp A A

def kksGram (C : ClassicalSpace V) (b : Basis ι ℝ E) (φ : E → Chart V) (x : E) : ℝ :=
  Real.sqrt |(LinearMap.BilinForm.toMatrix b (kksPullback C φ x)).det| /
    (2 * Real.pi) ^ (Fintype.card ι / 2)

theorem ParamDensity.gram {b : Basis ι ℝ E} {φ : E → Chart V} {x : E} {w : ℝ}
    (h : ParamDensity C b φ x w) : w = kksGram C b φ x := by
  obtain ⟨_,hd,v,hv,rfl⟩ := h
  have he : LinearMap.BilinForm.toMatrix b (kksPullback C φ x) = frameMatrix v := by
    ext i j
    rw [BilinForm.toMatrix_apply]
    change kksAmbient C (φ x) (fderiv ℝ φ x (b i)) (fderiv ℝ φ x (b j)) = _
    rw [hv,hv,kksAmbient_tangent]
    rfl
  rw [kksGram,he,frameDensity,hd]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
