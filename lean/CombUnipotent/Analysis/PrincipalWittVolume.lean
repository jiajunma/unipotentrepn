import CombUnipotent.Analysis.PrincipalWittPhase

/-! # Unimodularity of both linear column actions -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QMat
open Real MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace ENNReal

variable {s : Form}

def disc : Set Column := {x | dot x x ≤ 1}

theorem dot_self (x : Column) : dot x x = ‖x.1‖^2 + ‖x.2‖^2 := by
  rw [dot,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]

theorem disc_closed : IsClosed disc := by
  unfold disc dot
  exact isClosed_le (by fun_prop) continuous_const

theorem disc_finite : volume disc ≠ ⊤ := by
  apply ne_of_lt
  apply lt_of_le_of_lt (measure_mono (t := Metric.closedBall (0 : Column) 1) _)
    (measure_closedBall_lt_top (μ := volume))
  intro x hx
  change dot x x ≤ 1 at hx
  rw [dot_self] at hx
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
  constructor <;> nlinarith [sq_nonneg ‖x.1‖,sq_nonneg ‖x.2‖]

theorem disc_pos : volume disc ≠ 0 := by
  have h : IsOpen {x : Column | dot x x < 1} := isOpen_lt (by unfold dot; fun_prop) continuous_const
  have hp : (0 : Column) ∈ {x : Column | dot x x < 1} := by simp [dot]
  exact (lt_of_lt_of_le (h.measure_pos volume ⟨0,hp⟩)
    (measure_mono (show {x : Column | dot x x < 1} ⊆ disc from fun x hx ↦ le_of_lt (show dot x x < 1 from hx)))).ne'

theorem act_compact_volume (k : K s) :
    MeasurePreserving (act (k : Iso s)) volume volume := by
  have h : (act (k : Iso s)) ⁻¹' disc = disc := by
    ext x
    change dot (act (k : Iso s) x) (act (k : Iso s) x) ≤ 1 ↔ dot x x ≤ 1
    rw [dot_compact]
  let : (volume : Measure Column).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure H).prod (volume : Measure H)).IsAddHaarMeasure
  let c := addHaarScalarFactor (volume.map (act (k : Iso s))) (volume : Measure Column)
  have hc : volume.map (act (k : Iso s)) = c • volume := isAddLeftInvariant_eq_smul _ _
  have he := congrArg (fun μ : Measure Column ↦ μ disc) hc
  change volume.map (act (k : Iso s)) disc = (c • (volume : Measure Column)) disc at he
  rw [map_apply (act _).continuous.measurable disc_closed.measurableSet,h,smul_apply,
    ENNReal.smul_def,smul_eq_mul] at he
  have hc' : c = 1 := by
    apply ENNReal.coe_injective
    rw [ENNReal.coe_one]
    exact (ENNReal.mul_left_inj disc_pos disc_finite).mp (he.symm.trans (one_mul _).symm)
  exact ⟨(act _).continuous.measurable,by rw [hc,hc',one_smul]⟩

theorem act_a_volume (s : Form) (t : ℝ) :
    MeasurePreserving (act ((matrices s).plane.a t)) volume volume := by
  refine ⟨(act _).continuous.measurable,?_⟩
  have he : ⇑(act ((matrices s).plane.a t)) =
      Prod.map (exp t • · : H → H) (exp (-t) • · : H → H) := funext (act_a s t)
  rw [he]
  change Measure.map _ ((volume : Measure H).prod (volume : Measure H)) = _
  rw [← map_prod_map _ _ (measurable_const_smul _) (measurable_const_smul _),
    map_addHaar_smul _ (exp_pos _).ne',map_addHaar_smul _ (exp_pos _).ne',
    Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,← ENNReal.ofReal_mul (abs_nonneg _),
    ← abs_mul,← mul_inv,← mul_pow,← exp_add,add_neg_cancel,exp_zero,
    one_pow,inv_one,abs_one,ENNReal.ofReal_one,one_smul]
  rfl

theorem act_volume (g : Iso s) : MeasurePreserving (act g) volume volume := by
  obtain ⟨k,l,he⟩ := kak s g
  have h := (act_compact_volume k).comp
    ((act_a_volume s ((matrices s).plane.radial g)).comp (act_compact_volume l))
  have h' : ⇑(act g) = act k.val ∘ (act ((matrices s).plane.a ((matrices s).plane.radial g)) ∘
      act l.val) := by
    funext x
    conv_lhs => rw [he,act_mul,act_mul]
    rfl
  rw [h']
  exact h

end BMSZ.Analysis.Principal.Model.QMat
