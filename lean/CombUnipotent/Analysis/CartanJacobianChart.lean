import CombUnipotent.Analysis.CartanJacobian
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Change of variables in a family of group coordinates

The domain can be a disjoint union of Borel pieces. Derivatives are
taken within overlaps, so imposing disjoint representatives along the
edges of angular charts does not demand smooth extensions across them.
-/

noncomputable section

namespace BMSZ.Analysis.Polar

open MeasureTheory Set
open scoped ENNReal

variable {G E : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E]

def overlap (F : E → G) (D : Set E) (g : G) :=
  D ∩ (fun x ↦ g * F x) ⁻¹' (F '' D)

def change (F : E → G) (B : G → E) (g : G) (x : E) := B (g * F x)

/-- The chart may fail to be injective at exceptional parameters.
Only the reverse transition into the regular chart is needed there. -/
structure Chart (G E : Type*) [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] where
  D : Set E
  F : E → G
  B : G → E
  domain : MeasurableSet D
  forward : Measurable F
  backward : Measurable B
  read : LeftInvOn B F D
  exceptional : Set E
  Z : E → G
  regular : ∀ g : G, DifferentiableOn ℝ (change Z B g)
    (exceptional ∩ (fun x ↦ g * Z x) ⁻¹' (F '' D))
  deriv : G → E → E →L[ℝ] E
  smooth : ∀ g x, x ∈ overlap F D g →
    HasFDerivWithinAt (change F B g) (deriv g x) (overlap F D g) x

namespace Chart

variable (P : Chart G E)

theorem decode {y : G} (hy : y ∈ P.F '' P.D) :
    P.B y ∈ P.D ∧ P.F (P.B y) = y := by
  obtain ⟨x,hx,rfl⟩ := hy
  rw [P.read hx]
  exact ⟨hx,rfl⟩

variable [MeasurableEq G]

theorem embedding : MeasurableEmbedding (P.D.domRestrict P.F) := by
  refine ⟨?_, P.forward.comp measurable_subtypeVal, ?_⟩
  · exact fun x y h ↦ Subtype.ext (P.read.injOn x.property y.property h)
  · intro s hs
    have h : P.D.domRestrict P.F '' s =
        P.B ⁻¹' (Subtype.val '' s) ∩ {g | P.F (P.B g) = g} := by
      ext g
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨⟨x,hx,(P.read x.property).symm⟩,(P.decode ⟨x,x.property,rfl⟩).2⟩
      · rintro ⟨⟨x,hx,h⟩,hg⟩
        exact ⟨x,hx, (congrArg P.F h).trans hg⟩
    rw [h]
    exact (((MeasurableEmbedding.subtypeVal P.domain).measurableSet_image' hs).preimage
      P.backward).inter (measurableSet_eq_fun (P.forward.comp P.backward) measurable_id)

theorem target : MeasurableSet (P.F '' P.D) := by
  have h : MeasurableSet (range (P.F ∘ (Subtype.val : P.D → E))) :=
    P.embedding.measurableSet_range
  rwa [Set.range_comp,Subtype.range_coe] at h

theorem meas [MeasurableMul₂ G] (g : G) : MeasurableSet (overlap P.F P.D g) :=
  P.domain.inter (P.target.preimage (measurable_const.mul P.forward))

omit [MeasurableEq G] in
theorem transport {g : G} {x : E} (hx : x ∈ overlap P.F P.D g) :
    change P.F P.B g x ∈ overlap P.F P.D g⁻¹ ∧
    P.F (change P.F P.B g x) = g * P.F x ∧
    change P.F P.B g⁻¹ (change P.F P.B g x) = x := by
  have h := P.decode (y := g * P.F x) hx.2
  refine ⟨⟨h.1,?_⟩,h.2,?_⟩
  · change g⁻¹ * P.F (P.B (g * P.F x)) ∈ P.F '' P.D
    rw [h.2,inv_mul_cancel_left]
    exact mem_image_of_mem _ hx.1
  · rw [change,change,h.2,inv_mul_cancel_left,P.read hx.1]

variable [FiniteDimensional ℝ E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [MeasurableEq G] in
theorem overlap_ae (hcov : (P.F '' P.D)ᶜ ⊆ P.Z '' P.exceptional) (hn : μ P.exceptional = 0) (g : G) :
    overlap P.F P.D g =ᵐ[μ] P.D := by
  refine ae_eq_set.mpr ⟨by rw [overlap,sdiff_eq_empty.mpr inter_subset_left, measure_empty],?_⟩
  let T := P.exceptional ∩ (fun x ↦ g⁻¹ * P.Z x) ⁻¹' (P.F '' P.D)
  have hT : μ T = 0 := measure_mono_null inter_subset_left hn
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    μ (P.regular g⁻¹) hT)
  rintro x ⟨hx,ht⟩
  have h : g * P.F x ∉ P.F '' P.D := fun h ↦ ht ⟨hx,h⟩
  obtain ⟨z,hz,he⟩ := hcov h
  have hz' : g⁻¹ * P.Z z = P.F x := by rw [he,inv_mul_cancel_left]
  refine ⟨z,⟨hz,?_⟩,?_⟩
  · change g⁻¹ * P.Z z ∈ P.F '' P.D
    exact hz'.symm ▸ mem_image_of_mem _ hx
  · rw [change,hz',P.read hx]

variable [MeasurableMul₂ G] (w : E → ℝ)

/-- A left invariant density in coordinates is determined by the
determinant cocycle of the coordinate changes. -/
def volumeForm : Measure G :=
  (((μ.withDensity (fun x ↦ ENNReal.ofReal (w x))).restrict P.D)).map P.F

omit [BorelSpace E] [MeasurableMul₂ G] in
theorem sigma : SigmaFinite (P.volumeForm μ w) := by
  unfold volumeForm
  rw [← map_comap_subtypeVal P.domain, Measure.map_map P.forward measurable_subtypeVal]
  exact P.embedding.sigmaFinite_map

omit [MeasurableEq G] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
    [MeasurableMul₂ G] in
theorem volumeForm_apply (s : Set G) (hs : MeasurableSet s) :
    P.volumeForm μ w s =
      ∫⁻ x in P.D ∩ P.F ⁻¹' s, ENNReal.ofReal (w x) ∂μ := by
  rw [volumeForm,Measure.map_apply P.forward hs,
    Measure.restrict_apply (P.forward hs),inter_comm,
    withDensity_apply _ (P.domain.inter (P.forward hs))]

theorem overlap_change (hw : ∀ g x, x ∈ overlap P.F P.D g →
      |(P.deriv g x).det| * w (change P.F P.B g x) = w x)
    (g : G) (s : Set G) (hs : MeasurableSet s) :
    (∫⁻ x in overlap P.F P.D g ∩ (fun z ↦ g * P.F z) ⁻¹' s, ENNReal.ofReal (w x) ∂μ) =
    ∫⁻ x in overlap P.F P.D g⁻¹ ∩ P.F ⁻¹' s, ENNReal.ofReal (w x) ∂μ := by
  have hl : MeasurableSet ((fun y ↦ g * y) ⁻¹' s) :=
    (measurable_const.mul measurable_id) hs
  let V (a : G) (S : Set G) := overlap P.F P.D a ∩ P.F ⁻¹' S
  change (∫⁻ x in V g ((fun y ↦ g * y) ⁻¹' s), ENNReal.ofReal (w x) ∂μ) =
    ∫⁻ x in V g⁻¹ s, ENNReal.ofReal (w x) ∂μ
  let T := (fun y ↦ g * y) ⁻¹' s
  have ht : MeasurableSet (V g T) := (P.meas g).inter (P.forward hl)
  have he : change P.F P.B g '' V g T = V g⁻¹ s := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨h,h',-⟩ := P.transport hx.1
      refine ⟨h,?_⟩
      exact (show P.F (change P.F P.B g x) ∈ s from h'.symm ▸
        (show g * P.F x ∈ s from hx.2))
    · intro hy
      obtain ⟨h,h',h''⟩ := P.transport hy.1
      rw [inv_inv] at h h''
      refine ⟨_,⟨h,?_⟩,h''⟩
      change g * P.F (change P.F P.B g⁻¹ y) ∈ s
      rw [h',mul_inv_cancel_left]
      exact hy.2
  have hi : InjOn (change P.F P.B g) (V g T) :=
    LeftInvOn.injOn (s := V g T) (f₁' := change P.F P.B g⁻¹) (fun _ hx ↦ (P.transport hx.1).2.2)
  rw [← he, lintegral_image_eq_lintegral_abs_det_fderiv_mul
    μ ht (fun x hx ↦ (P.smooth g x hx.1).mono inter_subset_left) hi]
  refine setLIntegral_congr_fun ht fun x hx ↦ ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _), hw g x hx.1]

theorem invariant (hcov : (P.F '' P.D)ᶜ ⊆ P.Z '' P.exceptional) (hn : μ P.exceptional = 0)
    (hw : ∀ g x, x ∈ overlap P.F P.D g →
      |(P.deriv g x).det| * w (change P.F P.B g x) = w x) :
    (P.volumeForm μ w).IsMulLeftInvariant := by
  constructor
  intro g
  ext1 s hs
  have hl : MeasurableSet ((fun y ↦ g * y) ⁻¹' s) :=
    (measurable_const.mul measurable_id) hs
  rw [Measure.map_apply (show Measurable (fun x : G ↦ g * x) from measurable_const.mul measurable_id) hs,
    P.volumeForm_apply μ w _ hl, P.volumeForm_apply μ w s hs]
  let V (a : G) (S : Set G) := overlap P.F P.D a ∩ P.F ⁻¹' S
  have hV (a : G) (S : Set G) :
      μ.restrict (P.D ∩ P.F ⁻¹' S) = μ.restrict (V a S) := by
    apply Measure.restrict_congr_set
    filter_upwards [P.overlap_ae μ hcov hn a] with x hx
    simp only [V, mem_inter_iff, ← hx]
  rw [hV g _,hV g⁻¹ _]
  exact P.overlap_change μ w hw g s hs

theorem haar [MeasurableInv G] (dg : Measure G) [SigmaFinite dg]
    [dg.IsMulLeftInvariant] [NeZero dg]
    (hcov : (P.F '' P.D)ᶜ ⊆ P.Z '' P.exceptional)
    (hn : μ P.exceptional = 0) (hd : 0 < μ P.D)
    (hm : Measurable w) (hp : ∀ x ∈ P.D, 0 < w x)
    (hw : ∀ g x, x ∈ overlap P.F P.D g →
      |(P.deriv g x).det| * w (change P.F P.B g x) = w x) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ dg = c • P.volumeForm μ w := by
  let ν := P.volumeForm μ w
  have : SigmaFinite ν := P.sigma μ w
  have : ν.IsMulLeftInvariant := P.invariant μ w hcov hn hw
  have hnz : 0 < ν univ := by
    change 0 < P.volumeForm μ w univ
    rw [ P.volumeForm_apply μ w univ
      MeasurableSet.univ, preimage_univ,inter_univ,lintegral_pos_iff_support hm.ennreal_ofReal]
    exact lt_of_lt_of_le hd (by
      rw [Measure.restrict_apply (measurableSet_support hm.ennreal_ofReal)]
      exact measure_mono fun x hx ↦
        ⟨(ENNReal.ofReal_pos.mpr (hp x hx)).ne',hx⟩)
  obtain ⟨s,_,_,hs,hs'⟩ := Measure.exists_subset_measure_lt_top MeasurableSet.univ hnz
  have he := measure_eq_div_smul dg ν hs.ne' hs'.ne
  let c := dg s / ν s
  obtain ⟨t,_,_,ht,ht'⟩ := Measure.exists_subset_measure_lt_top MeasurableSet.univ
      (Measure.measure_univ_pos.mpr (NeZero.ne dg))
  have ht0 : dg t = c * ν t := by
    exact (congrArg (fun d : Measure G ↦ d t) he).trans rfl
  rw [ht0] at ht ht'
  exact ⟨c,left_ne_zero_of_mul ht.ne',
    (ENNReal.mul_lt_top_iff.mp ht').resolve_right (by simp [left_ne_zero_of_mul ht.ne',
      right_ne_zero_of_mul ht.ne']) |>.1.ne, he⟩

end Chart
end BMSZ.Analysis.Polar
