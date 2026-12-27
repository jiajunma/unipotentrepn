import CombUnipotent.Analysis.SharpHaar

/-! # A local lower estimate suffices for necessity on both groups -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar Real MeasureTheory
open scoped Classical

variable {S T : Signature} {μ W : ℝ}
open ActualMargins
open SectionTen.InductionStep

def localModel (S T : Signature) (μ W ε : ℝ) :=
  (strip S ε ×ˢ strip T ε).indicator (model S T μ W)

theorem local_measurable (S T : Signature) (μ W ε : ℝ) : Measurable (localModel S T μ W ε) :=
  (model_measurable S T μ W).indicator ((strip_open S ε).prod (strip_open T ε)).measurableSet

theorem local_nonneg (S T : Signature) (μ W ε : ℝ) (z : Pair S T) :
    0 ≤ localModel S T μ W ε z :=
  Set.indicator_nonneg (fun _ _ ↦ (model_pos S T μ W _).le) _

variable {B A : ClassicalGroup} {ε : ℝ}

theorem local_necessary (h : A.sig.kind = B.sig.kind.dual) (hε : 0 < ε)
    (hi : Integrable (localModel B.sig A.sig μ W ε ∘ coords B A) (B.dg.prod A.dg)) :
    Margins B.sig A.sig B.sig.kind.alpha B.sig.kind.beta
      (first B.sig A.sig μ) (last B.sig A.sig W) := by
  have := B.σfinite
  have := A.σfinite
  let L := B.native.haar B.dg
  let M := A.native.haar A.dg
  have hc := (integrable_product_iff L M B.continuous.measurable A.continuous.measurable _
    (local_measurable _ _ _ _ _) (local_nonneg _ _ _ _ _)).mp hi
  let k := kernel B.sig A.sig B.sig.kind.alpha B.sig.kind.beta
    (first B.sig A.sig μ) (last B.sig A.sig W)
  let r := (strip B.sig ε ×ˢ strip A.sig ε).indicator k
  have eq : (fun z ↦ localModel B.sig A.sig μ W ε z * A.sig.restricted M.region M.b z.2 *
      B.sig.restricted L.region L.b z.1) = fun z ↦ (L.b*M.b) * r z := by
    funext z
    unfold localModel r
    rw [show M.region = _ from full_chamber A,show L.region = _ from full_chamber B]
    by_cases hz : z ∈ strip B.sig ε ×ˢ strip A.sig ε
    · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz,model_density h]
    simp [Set.indicator_of_notMem hz]
  rw [eq,integrable_const_mul_iff (mul_pos L.pos M.pos).ne'.isUnit _] at hc
  have hp (z) : 0 ≤ r z := Set.indicator_nonneg (fun _ _ ↦ kernel_nonneg _ _ _ _ _ _ _) _
  exact necessary_strip B.sig.kind.alpha_pos B.sig.kind.beta_pos.le hε
    ((lintegral_ofReal_ne_top_iff_integrable hc.aestronglyMeasurable
      (Filter.Eventually.of_forall hp)).mpr hc)

theorem local_lower {Y : Type*} [NormedAddCommGroup Y] {f : B.G × A.G → Y}
    (h : A.sig.kind = B.sig.kind.dual) (hε : 0 < ε)
    (hi : Integrable f (B.dg.prod A.dg)) (K : ℝ)
    (hl : ∀ z, moment (B.native.coord z.1) < ε → moment (A.native.coord z.2) < ε →
      model B.sig A.sig μ W (coords B A z) ≤ K * ‖f z‖) :
    Margins B.sig A.sig B.sig.kind.alpha B.sig.kind.beta
      (first B.sig A.sig μ) (last B.sig A.sig W) := by
  apply local_necessary h hε
  apply (hi.norm.const_mul |K|).mono'
    ((local_measurable _ _ _ _ _).comp (coords_measurable B A)).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun z ↦ ?_
  rw [Function.comp_apply,Real.norm_of_nonneg (local_nonneg _ _ _ _ _ _)]
  by_cases hz : coords B A z ∈ strip B.sig ε ×ˢ strip A.sig ε
  · rw [localModel,Set.indicator_of_mem hz]
    exact (hl z hz.1 hz.2).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  rw [localModel,Set.indicator_of_notMem hz]
  exact mul_nonneg (abs_nonneg _) (norm_nonneg _)

end BMSZ.Analysis.Sharp
