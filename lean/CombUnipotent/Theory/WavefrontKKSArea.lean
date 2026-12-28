import CombUnipotent.Theory.WavefrontKKSBasis
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Change of variable between two parameter spaces -/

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

omit [DecidableEq ι] [DecidableEq κ] [FiniteDimensional ℝ F] in
theorem kksBasis_integral {b : Basis ι ℝ E} {d : Basis κ ℝ F} {L : E ≃L[ℝ] F}
    (hl : b.addHaar.map L = d.addHaar) {S : Set E} (hs : MeasurableSet S)
    {r : E → F} (hi : Set.InjOn r S) (hr : ∀ x ∈ S, DifferentiableAt ℝ r x)
    (q : F → ℝ≥0∞) :
    (∫⁻ y in r '' S, q y ∂d.addHaar) = ∫⁻ x in S, ENNReal.ofReal
      |LinearMap.det (fderiv ℝ (L.symm ∘ r) x).toLinearMap| * q (r x) ∂b.addHaar := by
  let t := L.symm ∘ r
  have hh : MeasurableEmbedding L := L.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have he : L ⁻¹' (r '' S) = t '' S := by
    rw [show r = L ∘ t from (funext fun _ ↦ (L.apply_symm_apply _).symm),Set.image_comp,
      Set.preimage_image_eq _ L.injective]
  have ht : Set.InjOn t S :=
    fun _ hx _ hy h ↦ hi hx hy (L.symm.injective h)
  have hd (x : E) (hx : x ∈ S) : DifferentiableAt ℝ t x := L.symm.differentiableAt.comp x (hr x hx)
  rw [← hl,hh.restrict_map,hh.lintegral_map,he,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul _
      hs (fun x hx ↦ (hd x hx).hasFDerivAt.hasFDerivWithinAt) ht]
  apply setLIntegral_congr_fun hs
  intro x _
  change ENNReal.ofReal |LinearMap.det (fderiv ℝ t x).toLinearMap| * q (L (L.symm (r x))) = _
  rw [L.apply_symm_apply]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
