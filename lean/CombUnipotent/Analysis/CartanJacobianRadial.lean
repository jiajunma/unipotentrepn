import CombUnipotent.Analysis.CartanJacobianWalls
import CombUnipotent.Analysis.SymplecticQuotient

/-!
# Cartan integration from polar coordinates and their first derivatives

The input consists of coordinate functions and first order data. No
measure identity in group coordinates or null set in the group is used.
-/

noncomputable section
namespace BMSZ.Analysis.Polar

open Real MeasureTheory Set RootDensity
open scoped ENNReal

variable {G X : Type*} [Group G] [MeasurableSpace G] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [MeasureSpace X]

/-- Borel angular representatives and regular Cartan parameters.
A measurable determinant allows a finite union of coordinate pieces.
The singular part is covered using the same dimensions. -/
structure KAK (R : Signature) (t : G → Coord R.rank) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X] where
  m : ℕ
  P : Chart G (X × Coord R.rank)
  H : Differential R m P
  angles : Set X
  region : Set (Coord R.rank)
  subset : region ⊆ R.chamber
  meas : MeasurableSet region
  large : 0 < volume region
  angleMeas : MeasurableSet angles
  angleLarge : 0 < volume angles
  domain : P.D = angles ×ˢ (region \ walls R)
  wall : ∃ N : Set X, volume N = 0 ∧ P.exceptional ⊆ N ×ˢ univ ∪ univ ×ˢ walls R
  regular : ∀ x ∈ angles, (H.A x).det ≠ 0
  measurable : Measurable (fun x ↦ (H.A x).det)
  finite : IntegrableOn (fun x ↦ (H.A x).det) angles
  coord : ∀ x ∈ P.D, t (P.F x) = x.2

namespace KAK

variable {R : Signature} {t : G → Coord R.rank} (K : KAK R t X)

theorem null : volume K.P.exceptional = 0 := by
  obtain ⟨N,hn,h⟩ := K.wall
  exact exceptional_null R hn h

theorem pos : 0 < volume K.P.D := by
  rw [K.domain,Measure.volume_eq_prod,Measure.prod_prod,measure_congr (off_walls R K.region)]
  exact ENNReal.mul_pos K.angleLarge.ne' K.large.ne'

theorem weight_pos (x : X × Coord R.rank) (hx : x ∈ K.P.D) : 0 < K.H.weight x := by
  rw [K.domain] at hx
  exact mul_pos (abs_pos.mpr (K.regular x.1 hx.1)) (abs_pos.mpr (root_ne R hx.2.2))

theorem absMeas : Measurable (fun x ↦ |(K.H.A x).det|) :=
  continuous_abs.measurable.comp K.measurable

theorem weight_meas : Measurable K.H.weight :=
  (K.absMeas.comp measurable_fst).mul
    ((root_cont R).abs.measurable.comp measurable_snd)

def angular : ℝ≥0∞ := ∫⁻ a in K.angles, ENNReal.ofReal |(K.H.A a).det|

theorem angular_pos : 0 < K.angular := by
  rw [angular,lintegral_pos_iff_support K.absMeas.ennreal_ofReal,
    Measure.restrict_apply (measurableSet_support K.absMeas.ennreal_ofReal)]
  exact lt_of_lt_of_le K.angleLarge (measure_mono fun x hx ↦
    ⟨(ENNReal.ofReal_pos.mpr (abs_pos.mpr (K.regular x hx))).ne',hx⟩)

theorem angular_finite : K.angular ≠ ∞ := by
  simpa only [angular,Real.eNorm_eq_ofReal_abs] using K.finite.2.ne

variable [FiniteDimensional ℝ X] [BorelSpace X]
    [Measure.IsAddHaarMeasure (volume : Measure X)]

omit [BorelSpace X] in
theorem radial (ht : Measurable t) (f : Coord R.rank → ℝ) (hf : Measurable f) :
    (∫⁻ g, ENNReal.ofReal (f (t g)) ∂K.P.volumeForm volume K.H.weight) =
      K.angular * ∫⁻ x in K.region, ENNReal.ofReal (R.rootProd sinh x) *
        ENNReal.ofReal (f x) := by
  have hm : Measurable fun x : X × Coord R.rank ↦ ENNReal.ofReal (f (t (K.P.F x))) :=
    (hf.comp (ht.comp K.P.forward)).ennreal_ofReal
  rw [Chart.volumeForm,lintegral_map (f := fun g ↦ ENNReal.ofReal (f (t g))) (hf.comp ht).ennreal_ofReal K.P.forward,
    setLIntegral_withDensity_eq_setLIntegral_mul volume K.weight_meas.ennreal_ofReal hm K.P.domain]
  let a := fun y ↦ ENNReal.ofReal |(K.H.A y).det|
  let b := fun x ↦ ENNReal.ofReal (R.rootProd sinh x) * ENNReal.ofReal (f x)
  trans ∫⁻ x in K.P.D, a x.1 * b x.2
  · refine setLIntegral_congr_fun K.P.domain fun x hx ↦ ?_
    have hr : x.2 ∈ R.chamber := K.subset (show x ∈ K.angles ×ˢ (K.region \ walls R)
      by rwa [← K.domain]).2.1
    simp only [a,b,Pi.mul_apply,Differential.weight,K.coord x hx,ENNReal.ofReal_mul (abs_nonneg _),
      abs_of_nonneg (R.product_bound x.2 hr).1,mul_assoc]
  · rw [K.domain,Measure.volume_eq_prod,← Measure.prod_restrict,
      Measure.restrict_congr_set (off_walls R K.region), lintegral_prod_mul (f := a) (g := b)
        K.absMeas.ennreal_ofReal.aemeasurable
        (((root_cont R).measurable.ennreal_ofReal.mul hf.ennreal_ofReal).aemeasurable)]
    rfl

variable [MeasurableMul₂ G] [MeasurableInv G] [MeasurableEq G]
    (dg : Measure G) [SigmaFinite dg] [dg.IsMulLeftInvariant] [NeZero dg]

theorem cartan_integration (hc : (K.P.F '' K.P.D)ᶜ ⊆ K.P.Z '' K.P.exceptional)
    (ht : Measurable t) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Coord R.rank → ℝ, Measurable f → (∀ x, 0 ≤ f x) →
      (∫⁻ g, ENNReal.ofReal (f (t g)) ∂dg) =
        ∫⁻ x, ENNReal.ofReal (f x * R.restricted K.region C x) := by
  have : Measure.IsAddHaarMeasure (volume : Measure (X × Coord R.rank)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  obtain ⟨c,hc,hf,h⟩ := K.P.haar volume K.H.weight dg hc K.null K.pos K.weight_meas
    K.weight_pos K.H.transition
  let b := c * K.angular
  have hb : b ≠ 0 := mul_ne_zero hc K.angular_pos.ne'
  have hb' : b ≠ ∞ := ENNReal.mul_ne_top hf K.angular_finite
  refine ⟨b.toReal, ENNReal.toReal_pos hb hb', ?_⟩
  intro f hm hp
  rw [h, lintegral_smul_measure, smul_eq_mul, K.radial ht f hm, ← mul_assoc]
  let u (x : Coord R.rank) :=
    ENNReal.ofReal (R.rootProd sinh x) * ENNReal.ofReal (f x)
  have hu : Measurable u := (root_cont R).measurable.ennreal_ofReal.mul hm.ennreal_ofReal
  rw [← lintegral_const_mul b hu, ← lintegral_indicator K.meas]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ K.region
  · rw [indicator_of_mem hx,Signature.restricted,indicator_of_mem hx,ENNReal.ofReal_mul (hp x),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hb']
    simp only [u]
    ac_rfl
  · rw [indicator_of_notMem hx,Signature.restricted,indicator_of_notMem hx,mul_zero,
      ENNReal.ofReal_zero]

include K in
/-- The resulting density feeds both the single and double lifting estimates. -/
def formula (hc : (K.P.F '' K.P.D)ᶜ ⊆ K.P.Z '' K.P.exceptional)
    (ht : Measurable t) : Symplectic.Formula R t dg where
  region := K.region
  subset := K.subset
  meas := K.meas
  b := (K.cartan_integration dg hc ht).choose
  pos := (K.cartan_integration dg hc ht).choose_spec.1
  integral := (K.cartan_integration dg hc ht).choose_spec.2

end KAK
end BMSZ.Analysis.Polar
