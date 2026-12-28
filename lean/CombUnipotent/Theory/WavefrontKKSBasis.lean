import CombUnipotent.Theory.WavefrontKKSChange

/-! # The measure change between two ordered parameter bases -/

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

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

omit [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem kksBasis_map (b : Basis ι ℝ E) (L : E ≃L[ℝ] F) :
    b.addHaar.map L = (b.map L.toLinearEquiv).addHaar := by
  let := L.isAddHaarMeasure_map b.addHaar
  symm
  apply ((b.map L.toLinearEquiv).addHaar_eq_iff _).mpr
  rw [Measure.map_apply L.continuous.measurable
    (b.map L.toLinearEquiv).parallelepiped.isCompact.measurableSet,Basis.parallelepiped_map]
  change b.addHaar (L ⁻¹' (L '' (b.parallelepiped : Set E))) = 1
  rw [Set.preimage_image_eq _ L.injective]
  exact b.addHaar_self

omit [DecidableEq ι] [DecidableEq κ] in
theorem kksBasis_equiv (b : Basis ι ℝ E) (d : Basis κ ℝ F) (e : ι ≃ κ) :
    ∃ L : E ≃L[ℝ] F, (∀ i, L (b i) = d (e i)) ∧ b.addHaar.map L = d.addHaar := by
  let L := (b.equiv d e).toContinuousLinearEquiv
  refine ⟨L,fun i ↦ b.equiv_apply i d e,?_⟩
  rw [kksBasis_map]
  have h : b.map L.toLinearEquiv = d.reindex e.symm := by
    ext1 i
    rw [Basis.map_apply,Basis.reindex_apply]
    exact b.equiv_apply i d e
  rw [h,Basis.addHaar_reindex]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
