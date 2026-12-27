import CombUnipotent.Analysis.SharpIntegrable
import CombUnipotent.Analysis.SymplecticQuotient

/-! # The product of the two actual Cartan integration formulas -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar Real MeasureTheory
open scoped Classical

variable {a b D E : ℝ} {S T : Signature}
variable {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
  {dg : Measure G} {dh : Measure H} [SFinite dg] [SFinite dh]
  {t : G → Coord S.rank} {r : H → Coord T.rank}
  (L : Symplectic.Formula S t dg) (M : Symplectic.Formula T r dh)
  (ht : Measurable t) (hr : Measurable r)

def polar (S T : Signature) (t : G → Coord S.rank) (r : H → Coord T.rank) (x : G × H) :=
  (t x.1,r x.2)

include ht hr in
theorem polar_measurable : Measurable (polar S T t r) :=
  (ht.comp measurable_fst).prodMk (hr.comp measurable_snd)

include ht hr in
theorem product_formula (f : Pair S T → ℝ) (hf : Measurable f) (hp : ∀ z, 0 ≤ f z) :
    (∫⁻ w, ENNReal.ofReal (f (polar S T t r w)) ∂(dg.prod dh)) =
      ∫⁻ z : Pair S T, ENNReal.ofReal (f z * T.restricted M.region M.b z.2 *
        S.restricted L.region L.b z.1) ∂(volume.prod volume) := by
  let j := T.restricted M.region M.b
  let i := S.restricted L.region L.b
  have h₀ : Measurable fun w ↦ ENNReal.ofReal (f (polar S T t r w)) := (hf.comp (polar_measurable ht hr)).ennreal_ofReal
  have h₁ : Measurable fun w : G × Coord T.rank ↦ ENNReal.ofReal (f (t w.1,w.2) * j w.2) :=
    ((hf.comp ((ht.comp measurable_fst).prodMk measurable_snd)).mul
      (M.cartan.meas.comp measurable_snd)).ennreal_ofReal
  have h₂ : Measurable fun z : Pair S T ↦ ENNReal.ofReal (f z * j z.2 * i z.1) :=
    ((hf.mul (M.cartan.meas.comp measurable_snd)).mul
      (L.cartan.meas.comp measurable_fst)).ennreal_ofReal
  rw [lintegral_prod _ h₀.aemeasurable,lintegral_prod _ h₂.aemeasurable]
  calc
    _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f (t x,y) * j y) ∂volume ∂dg := by
      refine lintegral_congr fun x ↦ ?_
      exact M.integral (fun y ↦ f (t x,y)) (hf.comp (measurable_const.prodMk measurable_id))
        (fun _ ↦ hp _)
    _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (f (t x,y) * j y) ∂dg ∂volume :=
      lintegral_lintegral_swap h₁.aemeasurable
    _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (f (x,y) * j y * i x) ∂volume ∂volume := by
      refine lintegral_congr fun y ↦ ?_
      exact L.integral (fun x ↦ f (x,y) * j y)
        ((hf.comp (measurable_id.prodMk measurable_const)).mul measurable_const)
        (fun x ↦ mul_nonneg (hp _) ((T.restrictedDensity M.subset M.pos).nonneg y))
    _ = _ := (lintegral_lintegral_swap h₂.aemeasurable).symm

include ht hr in
theorem integrable_product_iff (f : Pair S T → ℝ) (hf : Measurable f) (hp : ∀ z, 0 ≤ f z) :
    Integrable (f ∘ polar S T t r) (dg.prod dh) ↔
    Integrable (fun z ↦ f z * T.restricted M.region M.b z.2 * S.restricted L.region L.b z.1)
      (volume.prod volume) := by
  have h₀ := hf.comp (polar_measurable ht hr)
  have h₁ : Measurable fun z ↦ f z * T.restricted M.region M.b z.2 * S.restricted L.region L.b z.1 :=
    (hf.mul (M.cartan.meas.comp measurable_snd)).mul (L.cartan.meas.comp measurable_fst)
  have h₂ (z : Pair S T) : 0 ≤ f z * T.restricted M.region M.b z.2 * S.restricted L.region L.b z.1 :=
    mul_nonneg (mul_nonneg (hp _) ((T.restrictedDensity M.subset M.pos).nonneg _))
      ((S.restrictedDensity L.subset L.pos).nonneg _)
  rw [← lintegral_ofReal_ne_top_iff_integrable h₀.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ hp _),
    ← lintegral_ofReal_ne_top_iff_integrable h₁.aestronglyMeasurable (Filter.Eventually.of_forall h₂)]
  exact not_congr (iff_of_eq (congrArg (· = ⊤) (product_formula L M ht hr f hf hp)))

end BMSZ.Analysis.Sharp
