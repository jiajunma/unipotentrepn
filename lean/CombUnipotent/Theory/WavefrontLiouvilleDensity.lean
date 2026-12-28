import CombUnipotent.Theory.WavefrontLiouvilleFrequency

/-! # The normalized Liouville density on the actual orbit tangent space -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (Isotropic.middle C P)}

variable {hp : Isotropic C P} (h : TangentRegular hp N X)
  {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

variable (U : realRadical C P ≃L[ℝ] realRadical C P)
    (hU : ∀ z y, 2 * Real.pi * inner ℝ z (U y) = radicalPhase C P z y)

def liouville (C : ClassicalSpace V) (X : Module.End ℂ V)
    (b : Basis ι ℝ (orbitTangent C X)) : ℝ :=
  Real.sqrt |(LinearMap.BilinForm.toMatrix b (kirillov C X)).det| /
    (2 * Real.pi) ^ (finrank ℝ (orbitTangent C X) / 2)

theorem liouville_nonneg (C : ClassicalSpace V) (X : Module.End ℂ V)
    (b : Basis ι ℝ (orbitTangent C X)) : 0 ≤ liouville C X b := by
  unfold liouville
  positivity

theorem TangentRegular.liouville_ratio (d : Basis ι ℝ (realRadical C P))
    (b : Basis κ ℝ (orbitTangent hp.adapted.space N)) :
    liouville C X (h.basis d b) =
      liouville hp.adapted.space N b *
        (|(LinearMap.BilinForm.toMatrix d (radicalPhase C P)).det| /
          (2 * Real.pi) ^ radicalDimension C P) := by
  rw [liouville,liouville,h.determinant,Real.sqrt_mul (abs_nonneg _),
    Real.sqrt_sq (abs_nonneg _),h.half_dimension,pow_add,div_mul_div_comm]

include hU in
theorem TangentRegular.liouville_frequency (d : OrthonormalBasis ι ℝ (realRadical C P))
    (b : Basis κ ℝ (orbitTangent hp.adapted.space N)) :
    liouville C X (h.basis d.toBasis b) =
      liouville hp.adapted.space N b * |LinearMap.det U.toLinearEquiv.toLinearMap| := by
  rw [h.liouville_ratio,frequency_determinant U hU,mul_div_cancel_left₀ _ (by positivity)]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
