import CombUnipotent.Analysis.DoubleComparison
import CombUnipotent.Theory.GoodAbsoluteEstimate

/-! # Pointwise control on every measurable slice of the triple tensor -/

noncomputable section

namespace BMSZ.Theory.GoodDoubleMoment
open Analysis MeasureTheory
open scoped Classical

variable {E F U V J Z : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [AddCommGroup J] [Module ℂ J] [TopologicalSpace J]
    [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
    {H G L : Type} [MeasurableSpace H] [MeasurableSpace G] [MeasurableSpace L]
    {dh : Measure H} {dg : Measure G} {ν : Measure L}
    {A : G → Pairing E U} {B : H × G → Pairing F V} {C : H → Pairing J Z}
    {a : G → ℝ} {b : H × G → ℝ} {d : H → ℝ}
    (P : Controlled A a) (Q : Controlled B b) (D : Controlled C d)
    (I : DoubleIntegral dh dg A B C)

include P Q D I in
theorem along {k : L → H × G} (hk : Measurable k) :
    ∃ (p : Seminorm ℂ (Triple E F J)) (q : Seminorm ℂ (Triple U V Z)),
      Continuous p ∧ Continuous q ∧
      ∀ x y, AEStronglyMeasurable (fun i ↦ I.integrand (k i) x y) ν ∧
        ∀ i, ‖I.integrand (k i) x y‖ ≤
          (a (k i).2 * b (k i) * d (k i).1) * p x * q y := by
  let P' := P.along hk.snd
  let Q' := Q.along hk
  let D' := D.along hk.fst
  obtain ⟨T,he,ht,_,hm⟩ := extend_integrand (dg := ν)
    (fun i ↦ tensorPair (A (k i).2) (B (k i))) P.hp Q.hp P.hr Q.hr
    (M := fun i ↦ a (k i).2 * b (k i)) (fun i ↦ mul_nonneg (P.nonneg _) (Q.nonneg _))
    (P'.bound.mul Q'.bound)
    (fun x y u v ↦ ((P'.meas x u).mul (Q'.meas y v)).aestronglyMeasurable)
  have hb : CoeffBound T (tensorGauge P.hp Q.hp) (tensorGauge P.hr Q.hr)
      (fun i ↦ a (k i).2 * b (k i)) := by
    intro i x y
    exact (ht i x y).trans_eq (by ring)
  obtain ⟨W,hW,hle,hc,hw⟩ := extend_integrand (dg := ν)
    (fun i ↦ tensorPair (T i) (C (k i).1))
    (continuous_tensorGauge P.hp Q.hp) D.hp (continuous_tensorGauge P.hr Q.hr) D.hr
    (M := fun i ↦ a (k i).2 * b (k i) * d (k i).1)
    (fun _ ↦ mul_nonneg (mul_nonneg (P.nonneg _) (Q.nonneg _)) (D.nonneg _))
    (hb.mul D'.bound)
    (fun x y u v ↦ (hm x u).mul (D'.meas y v).aestronglyMeasurable)
  have eq (i : L) (x y) : I.integrand (k i) x y = W i x y := by
    refine triple_ext _ _ (I.cont _) (hc _) ?_ x y
    intro x y j u v z
    rw [I.pure (k i).1 (k i).2]
    unfold triple pureTensor
    rw [hW]
    change _ = T i _ _ * C (k i).1 j z
    rw [he]
    rfl
  refine ⟨_,_,continuous_tensorGauge (continuous_tensorGauge P.hp Q.hp) D.hp,
    continuous_tensorGauge (continuous_tensorGauge P.hr Q.hr) D.hr,fun x y ↦ ?_⟩
  simp only [eq]
  exact ⟨hw x y,fun i ↦ hle i x y⟩

end BMSZ.Theory.GoodDoubleMoment
