import CombUnipotent.Theory.WavefrontLiouvilleHaar
import CombUnipotent.Theory.WavefrontLiouvilleChange

/-! # Liouville volume and the two Fourier Haar factors -/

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

variable (ν : Measure (realRadical C P)) [ν.IsAddHaarMeasure]

abbrev radicalLebesgue (C : ClassicalSpace V) (P : Submodule ℂ V) : Measure (realRadical C P) :=
  @volume ↥(realRadical C P) _

theorem normalizedHaar_density (hp : Isotropic C P) (η : Measure (realBlocks hp))
    [η.IsAddHaarMeasure] :
    normalizedHaar hp η ν U =
      ((radicalLebesgue C P).prod (η.prod
        (frequencyJacobian (E := ↥(realRadical C P)) U • (radicalLebesgue C P)))).map (transversal hp) := by
  rw [normalizedHaar,transverse_product]

theorem normalizedHaar_independent (hp : Isotropic C P) (η : Measure (realBlocks hp))
    [η.IsAddHaarMeasure] (ν' : Measure (realRadical C P)) [ν'.IsAddHaarMeasure] :
    normalizedHaar hp η ν U = normalizedHaar hp η ν' U := by
  rw [normalizedHaar_density,normalizedHaar_density]

include hU in
theorem TangentRegular.liouville_mass (d : OrthonormalBasis ι ℝ (realRadical C P))
    (b : Basis κ ℝ (orbitTangent hp.adapted.space N)) :
    liouville C X (h.basis d.toBasis b) = liouville hp.adapted.space N b *
      (((frequencyMass ν U)⁻¹ : ℝ≥0) : ℝ) * (ν.addHaarScalarFactor (radicalLebesgue C P) : ℝ) := by
  rw [h.liouville_frequency U hU,frequency_scalar ν U,NNReal.coe_mul,← mul_assoc,
    mul_assoc (liouville _ _ _),← NNReal.coe_mul,inv_mul_cancel₀ (frequency_nonzero ν U),
    NNReal.coe_one,mul_one]
  rfl

include hU in
theorem TangentRegular.liouville_paired (d : OrthonormalBasis ι ℝ (realRadical C P))
    (b : Basis κ ℝ (orbitTangent hp.adapted.space N)) (c : ℝ≥0) [NeZero c] :
    liouville C X (h.basis d.toBasis b) = liouville hp.adapted.space N b *
      (c : ℝ) *
        ((pairedHaar (E := ↥(realRadical C P)) U c).addHaarScalarFactor (radicalLebesgue C P) : ℝ) := by
  rw [h.liouville_mass U hU (pairedHaar (E := ↥(realRadical C P)) U c),pairedHaar_calibration]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
