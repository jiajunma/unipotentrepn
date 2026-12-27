import CombUnipotent.Analysis.SphericalRootsTriangular

/-! # Haar measure and the modular character from triangular root coordinates -/

noncomputable section
namespace BMSZ.Analysis.Positive.Triangular
open MeasureTheory MeasureTheory.Measure Real Set
open scoped ENNReal NNReal

variable {r n : ℕ} {B : Type*} [Group B] [TopologicalSpace B]

theorem map_fiber (f : Coord r × Coord n → Coord r × Coord n) (hf : Measurable f)
    (t : Coord r) (w : Coord n) (ha : ∀ x, (f x).1 = x.1 + t)
    (hd : ∀ a, Scales w (fun z ↦ (f (a,z)).2)) :
    Measure.map f volume = ENNReal.ofReal (exp (∑ i, w i)) • volume := by
  let c := ENNReal.ofReal (exp (∑ i, w i))
  ext S hs
  let g : Coord r × Coord n → ℝ≥0∞ := S.indicator (fun _ ↦ 1)
  have hg : Measurable g := measurable_const.indicator hs
  have he (μ : Measure (Coord r × Coord n)) : μ S = ∫⁻ x, g x ∂μ := by
    rw [show g = _ from rfl,lintegral_indicator hs,setLIntegral_const,one_mul]
  have h (a : Coord r) : (∫⁻ z : Coord n, g (f (a,z))) =
      c * ∫⁻ z : Coord n, g (a+t,z) := by
    have hm : Measurable (fun z ↦ (f (a,z)).2) :=
      hf.snd.comp (measurable_const.prodMk measurable_id')
    have hn : Measurable (fun z ↦ g (a+t,z)) :=
      hg.comp (measurable_const.prodMk measurable_id')
    have eh (z : Coord n) : f (a,z) = (a+t,(f (a,z)).2) := Prod.ext (ha _) rfl
    refine Eq.trans (lintegral_congr fun z ↦ congrArg g (eh z)) ?_
    rw [← lintegral_map hn hm,(hd a).map hm,lintegral_smul_measure,smul_eq_mul]
  rw [he,he (_ • _),lintegral_map hg hf,lintegral_smul_measure,smul_eq_mul]
  change (∫⁻ x, g (f x) ∂volume.prod volume) = c * (∫⁻ x, g x ∂volume.prod volume)
  rw [lintegral_prod (μ := volume) (ν := volume) _
    (show Measurable fun x ↦ g (f x) from hg.comp hf).aemeasurable]
  rw [lintegral_prod (μ := volume) (ν := volume) _ hg.aemeasurable]
  simp_rw [h]
  have hu : Measurable fun a : Coord r ↦ ∫⁻ z : Coord n, g (a+t,z) :=
    (show Measurable (Function.uncurry (fun a z ↦ g (a+t,z))) from
      hg.comp ((measurable_fst.add measurable_const).prodMk measurable_snd)).lintegral_prod_right
  rw [lintegral_const_mul _ hu,lintegral_add_right_eq_self (fun a ↦ ∫⁻ z, g (a,z)) t]

/-- Split torus followed by scalar nilpotent coordinates in increasing height.
The input consists of right translations and the torus action on root spaces. -/
structure Chart (B : Type*) [Group B] [TopologicalSpace B] (w : Coord r → Coord n) where
  split : (Coord r × Coord n) ≃ₜ B
  add : ∀ b c, (split.symm (b*c)).1 = (split.symm b).1 + (split.symm c).1
  right : ∀ b t, Translates (fun z ↦ (split.symm (split (t,z) * b)).2)
  one : split (0,0) = 1
  conjugate : ∀ t s z, (split (t,0))⁻¹ * split (s,z) * split (t,0) =
    split (s,dilate (w t) z)

namespace Chart
variable {w : Coord r → Coord n} (C : Chart B w)

def H (b : B) := (C.split.symm b).1

theorem H_cont : Continuous C.H := C.split.symm.continuous.fst

def axis (t : Coord r) := C.split (t,0)

theorem H_axis (t : Coord r) : C.H (C.axis t) = t := by
  rw [H,axis,C.split.symm_apply_apply]

theorem axis_comm (t u : Coord r) : C.axis t * C.axis u = C.axis u * C.axis t := by
  have h := C.conjugate t u 0
  have hz : dilate (w t) 0 = 0 := by ext; simp [dilate]
  rw [hz,mul_assoc,inv_mul_eq_iff_eq_mul] at h
  exact h.symm

theorem diagonal (b : B) (t : Coord r) :
    (C.axis t)⁻¹ * b * C.axis t = C.split (C.H b,dilate (w t) (C.split.symm b).2) := by
  have h := C.conjugate t (C.split.symm b).1 (C.split.symm b).2
  rwa [Prod.mk.eta,C.split.apply_symm_apply] at h

theorem H_mul (b c : B) : C.H (b*c) = C.H b + C.H c := C.add b c

theorem H_one : C.H 1 = 0 := by
  have h := C.H_mul 1 1
  rw [one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem H_inv (b : B) : C.H b⁻¹ = -C.H b := by
  rw [eq_neg_iff_add_eq_zero,← C.H_mul,inv_mul_cancel,C.H_one]

variable [IsTopologicalGroup B] [MeasurableSpace B] [BorelSpace B]

omit [MeasurableSpace B] [BorelSpace B] in
theorem right_preserving (b : B) :
    MeasurePreserving (fun x ↦ C.split.symm (C.split x*b)) volume volume := by
  have h : Measurable (fun x ↦ C.split.symm (C.split x*b)) :=
    (C.split.symm.continuous.comp (C.split.continuous.mul continuous_const)).measurable
  refine ⟨h,?_⟩
  have ha (x) : (C.split.symm (C.split x*b)).1 = x.1 + C.H b := by
    rw [C.add,C.split.symm_apply_apply,H]
  have hd (a : Coord r) : Scales (0 : Coord n) (fun z ↦ (C.split.symm (C.split (a,z)*b)).2) := by
    intro i x y he
    simp only [Pi.zero_apply,neg_zero,exp_zero,one_mul]
    have e := C.right b a i x y he
    linarith only [e]
  rw [map_fiber _ h _ _ ha hd]
  simp

def invSplit := C.split.trans (Homeomorph.inv B)
def db : Measure B := volume.map C.invSplit

instance : C.db.IsHaarMeasure where
  toIsFiniteMeasureOnCompacts := IsFiniteMeasureOnCompacts.map volume C.invSplit
  open_pos U hU h := by
    rw [db,Measure.map_apply C.invSplit.continuous.measurable hU.measurableSet]
    exact (hU.preimage C.invSplit.continuous).measure_ne_zero _
      (h.preimage C.invSplit.surjective)
  map_mul_left_eq_self b := by
    let f := fun x ↦ C.split.symm (C.split x * b⁻¹)
    have hf : MeasurePreserving f volume volume := C.right_preserving b⁻¹
    have he : (b * ·) ∘ C.invSplit = C.invSplit ∘ f := by
      ext1 x
      change b * (C.split x)⁻¹ = (C.split (C.split.symm (C.split x * b⁻¹)))⁻¹
      rw [C.split.apply_symm_apply,mul_inv_rev,inv_inv]
    rw [db,Measure.map_map (measurable_const_mul b) C.invSplit.continuous.measurable,he,
      ← Measure.map_map C.invSplit.continuous.measurable hf.measurable,hf.map_eq]

variable [LocallyCompactSpace B] [SecondCountableTopology B] [T2Space B]

theorem modular_axis (t : Coord r) : (modularCharacter (C.axis t) : ℝ) = exp (∑ i, w t i) := by
  let b := C.axis t
  let f := fun x ↦ C.split.symm (b⁻¹ * C.split x * b)
  have hf : Measurable f := (C.split.symm.continuous.comp
    ((continuous_const.mul C.split.continuous).mul continuous_const)).measurable
  have ha (x) : (f x).1 = x.1 + 0 := by
    change C.H (b⁻¹ * C.split x * b) = _
    rw [C.H_mul,C.H_mul,C.H_inv,add_comm (-_),add_assoc,neg_add_cancel,H,C.split.symm_apply_apply]
  let u := ENNReal.ofReal (exp (∑ i, w t i))
  have hd (s : Coord r) : Scales (w t) (fun z ↦ (f (s,z)).2) := by
    intro i x y _
    simp only [f,b,axis,C.conjugate,C.split.symm_apply_apply,dilate,mul_sub]
  have hm : Measure.map f volume = u • volume := map_fiber _ hf _ _ ha hd
  have he : (fun y ↦ b⁻¹ * y * b) ∘ C.invSplit = C.invSplit ∘ f := by
    ext1 x
    change b⁻¹ * (C.split x)⁻¹ * b =
      (C.split (C.split.symm (b⁻¹ * C.split x * b)))⁻¹
    rw [C.split.apply_symm_apply,mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc]
  have h : (modularCharacter b : ℝ≥0∞) • C.db = u • C.db := by
    change modularCharacterFun b • C.db = _
    rw [← map_right_mul_eq_modularCharacterFun_smul]
    have hleft := map_mul_left_eq_self (μ := C.db) b⁻¹
    conv_lhs => arg 2; rw [← hleft]
    rw [Measure.map_map (measurable_mul_const b) (measurable_const_mul b⁻¹),db,
      Measure.map_map ((measurable_mul_const b).comp (measurable_const_mul b⁻¹))
        C.invSplit.continuous.measurable]
    change Measure.map ((fun y ↦ b⁻¹ * y * b) ∘ C.invSplit) volume = _
    rw [he,← Measure.map_map C.invSplit.continuous.measurable hf,hm,Measure.map_smul]
    exact C.invSplit.continuous.aemeasurable
  obtain ⟨S,hS,hb⟩ := exists_compact_mem_nhds b
  have h₀ := congrArg (fun μ : Measure B ↦ μ S) h
  have hu : (modularCharacter b : ℝ≥0∞) = u :=
    (ENNReal.mul_left_inj (measure_pos_of_mem_nhds C.db hb).ne' hS.measure_lt_top.ne).mp h₀
  simpa only [u,ENNReal.coe_toReal,ENNReal.toReal_ofReal (exp_pos _).le] using congrArg ENNReal.toReal hu

end Chart
end BMSZ.Analysis.Positive.Triangular
