import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# The change of variables in Construction, Lemma 7.6

The variables in the initial integral are (g,x,h) with x in the compact
factor. The new variables are (x,h⁻¹g,h⁻¹), exactly the two group arguments
in the two open-cell maps. The normalization of the measures in the
open-cell disintegration is a separate input.
-/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory MeasureTheory.Measure

variable {G X : Type*} [Group G]

/-- Direct change of variables to the arguments of the two averages. -/
def changeVars (p : G × X × G) : X × G × G := (p.2.1,p.2.2⁻¹ * p.1,p.2.2⁻¹)

variable [MeasurableSpace G] [MeasurableSpace X]
  {μ : Measure G} {ν : Measure X}

section Change
variable [MeasurableMul₂ G] [MeasurableInv G] [SFinite μ] [SFinite ν]
  [IsMulLeftInvariant μ] [IsInvInvariant μ]

theorem preserves (μ : Measure G) (ν : Measure X) [SFinite μ] [SFinite ν]
    [IsMulLeftInvariant μ] [IsInvInvariant μ] :
    MeasurePreserving changeVars (μ.prod (ν.prod μ)) (ν.prod (μ.prod μ)) := by
  have h : MeasurePreserving (fun z : G × G ↦ (z.2⁻¹ * z.1,z.2⁻¹)) (μ.prod μ) (μ.prod μ) :=
    ((MeasurePreserving.id μ).prod (measurePreserving_inv μ)).comp
      (measurePreserving_swap.comp (measurePreserving_prod_inv_mul_swap μ μ))
  have ha := (measurePreserving_prodAssoc μ μ ν).symm MeasurableEquiv.prodAssoc
  exact measurePreserving_swap.comp (((h.prod (MeasurePreserving.id ν)).comp ha).comp
    ((MeasurePreserving.id μ).prod measurePreserving_swap))

theorem integrable_change {k : X × G × G → ℂ} (hk : Integrable k (ν.prod (μ.prod μ))) :
    Integrable (k ∘ changeVars) (μ.prod (ν.prod μ)) :=
  (preserves μ ν).integrable_comp_of_integrable hk

theorem integral_change {k : X × G × G → ℂ} (hk : Integrable k (ν.prod (μ.prod μ))) :
    ∫ p, k (changeVars p) ∂μ.prod (ν.prod μ) = ∫ q, k q ∂ν.prod (μ.prod μ) := by
  have hp := preserves μ ν
  have hm : AEStronglyMeasurable k ((μ.prod (ν.prod μ)).map changeVars) := by
    rw [hp.map_eq]
    exact hk.aestronglyMeasurable
  rw [← integral_map hp.measurable.aemeasurable hm,hp.map_eq]

end Change

omit [Group G]

/-- Fubini with explicit integrability on all three variables. -/
theorem three {Y : Type*} [MeasurableSpace Y] {ρ : Measure Y} [SFinite μ] [SFinite ν] [SFinite ρ]
    {k : G × X × Y → ℂ} (hk : Integrable k (μ.prod (ν.prod ρ))) :
    ∫ p, k p ∂μ.prod (ν.prod ρ) = ∫ g, ∫ x, ∫ h, k (g,x,h) ∂ρ ∂ν ∂μ := by
  rw [integral_prod k hk]
  apply integral_congr_ae
  filter_upwards [hk.prod_right_ae] with g hg
  exact integral_prod _ hg

theorem iterated_integrable {Y : Type*} [MeasurableSpace Y] {ρ : Measure Y}
    [SFinite μ] [SFinite ν] [SFinite ρ] {k : G × X × Y → ℂ}
    (hk : Integrable k (μ.prod (ν.prod ρ))) :
    Integrable (fun g ↦ ∫ x, ∫ h, k (g,x,h) ∂ρ ∂ν) μ := by
  apply hk.integral_prod_left.congr
  filter_upwards [hk.prod_right_ae] with g hg
  exact integral_prod _ hg

/-- A product majorant uniform in the compact variable. -/
theorem integrable_majorant [SFinite μ] [IsFiniteMeasure ν]
    {k : X × G × G → ℂ} (hk : AEStronglyMeasurable k (ν.prod (μ.prod μ)))
    {a b : G → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (h : ∀ x g h, ‖k (x,g,h)‖ ≤ a g * b h) :
    Integrable k (ν.prod (μ.prod μ)) := by
  apply ((integrable_const (μ := ν) (1 : ℝ)).mul_prod (ha.mul_prod hb)).mono' hk
  filter_upwards with p
  simpa only [one_mul] using h p.1 p.2.1 p.2.2

end BMSZ.Analysis.OpenCell
