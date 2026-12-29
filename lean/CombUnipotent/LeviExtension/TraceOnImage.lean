import CombUnipotent.LeviExtension.SeparatingTests

/-! # Equivalence between separating probes and the trace on the image -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.OpenCell Analysis.OpenCell.Frechet
open WavefrontRow.Incidence.Germs WavefrontRow.Incidence.Germs.Column
open GoodIntegral.OscillatorChoice.Rallis.CW.Images
open MeasureTheory Filter Topology
open scoped Classical


variable {G : Type} [Group G] [MeasurableSpace G] {μ : Measure G}
  {D : CharacterSpace G} {π : Theory.Action G}

/-- Evaluate the given character on every convolution with finite
dimensional image. The trace here is the ordinary trace on that image. -/
def TraceOnImage (μ : Measure G) (D : CharacterSpace G) (π : Theory.Action G) : Prop :=
  ∀ (f : D.test) (T : π.V →L[ℂ] π.V), FiniteDimensional ℂ T.range →
    (∀ (x : π.V) (L : π.V →L[ℂ] ℂ), L (T x) = ∫ g, f.val g * L (π.act g x) ∂μ) →
    D.trace π f = FiniteTrace.tr T.toLinearMap

/-- A basis of the range gives a presentation by continuous
functionals. This includes the zero operator. -/
theorem trace_on_image [SeparatingDual ℂ π.V] (h : Column.FiniteRule μ D π) :
    TraceOnImage μ D π := by
  intro f T hT ht
  let M := T.range
  let b := Module.finBasis ℂ M
  let v (i) := (b i).val
  let d (i) := (LinearMap.toContinuousLinearMap (b.coord i)).comp T.rangeRestrict
  have ha : ∀ x, ∀ L ∈ (Set.univ : Set (π.V →L[ℂ] ℂ)),
      (∫ g, f.val g * L (π.act g x) ∂μ) = ∑ i, d i x * L (v i) := by
    intro x L _
    rw [← ht]
    have e := congrArg (L.comp M.subtypeL) (b.sum_repr (T.rangeRestrict x))
    simp only [map_sum,map_smul,smul_eq_mul] at e
    exact e.symm
  have he : ∀ x, (∀ L ∈ (Set.univ : Set (π.V →L[ℂ] ℂ)), L x = 0) → x = 0 := by
    intro x hx
    by_contra hn
    obtain ⟨L,hL⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hn
    exact hL (hx L (Set.mem_univ _))
  rw [h f _ _ v d Set.univ he ha,FiniteTrace.tr,LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply]
  rfl

/-- Recover the separating-probe rule from the trace on the image.
Only existence of weak vector convolution is needed in this direction. -/
theorem finite_rule_of_image (h : TraceOnImage μ D π)
    (a : ∀ (f : D.test) (x : π.V), ∃ y : π.V, ∀ L : π.V →L[ℂ] ℂ,
      L y = ∫ g, f.val g * L (π.act g x) ∂μ) : Column.FiniteRule μ D π := by
  intro f I i v d S hs p
  exact (h f (presentation v d) (presentation_finite v d) (all_probes hs p (a f))).trans
    (presentation_trace v d)

/-- The scalar formulation has exactly the content of the ordinary
finite rank character identity, given vector convolution. -/
theorem finite_rule_iff [SeparatingDual ℂ π.V]
    (a : ∀ (f : D.test) (x : π.V), ∃ y : π.V, ∀ L : π.V →L[ℂ] ℂ,
      L y = ∫ g, f.val g * L (π.act g x) ∂μ) :
    Column.FiniteRule μ D π ↔ TraceOnImage μ D π :=
  ⟨trace_on_image,fun h ↦ finite_rule_of_image h a⟩

end BMSZ.Theory.LeviExtension
