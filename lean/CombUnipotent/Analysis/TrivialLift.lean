import CombUnipotent.Analysis.DoubleHaar

/-!
# The trivial-input lift on the whole ambient group

Here the scalar input is suppressed. This permits direct use of a
pairing on the oscillator space itself, including a tensor realization
arising from an orthogonal direct sum.
-/

noncomputable section
namespace BMSZ.Analysis
open MeasureTheory Real

variable {E U H L : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup U] [Module ℂ U]
  [TopologicalSpace E] [TopologicalSpace U] [IsTopologicalAddGroup E] [IsTopologicalAddGroup U]
  [MeasurableSpace H] [MeasurableSpace L] {dh : Measure H} {i : L}
  {n m : ℕ} {c ν ν' M N : ℝ} {Ξ J : Coord n → ℝ} {Ξ' : Coord m → ℝ} {t : L → Coord m}

/-- Proposition 6.12 for the trivial input, with the translations evaluated
on the original oscillator space and on its two radical quotients. -/
theorem trivial_lift (T : Cartan dh J) (Y : Density (c / 2) (c ^ 2) ν J)
    (Z : HC (c / 2) (c ^ 2) ν Ξ) (Z' : HC (c / 2) (c ^ 2) ν' Ξ')
    (hc : 0 < c) (he : 0 < M - 2 * ν)
    {A : L × H → Pairing E U}
    (P : Controlled A (fun z ↦ exp (joint (c / 2) (c ^ 2) M N (t z.1) (T.coord z.2))))
    (R : Move A i) (B : Pairing E U) (hB : ∀ x y, B x y = ∫ h, A (i,h) x y ∂dh) :
    (∀ k x y, Integrable (fun h ↦ A (k,h) x y) dh) ∧
    ∃ d : ReducedBound B R.left t c (N - ν' - loss (2*c) (M - 2*ν)) Ξ',
      ∀ k x y, Pairing.reduce B (d.act k (B.ker.mkQ x)) (B.flip.ker.mkQ y) =
        ∫ h, A (k,h) x y ∂dh := by
  let X : Input c (c ^ 2) ν (-ν) Ξ J (fun _ ↦ 1) :=
    ⟨hc,Z,Y,fun _ ↦ zero_le_one,trivial_bounded hc.le (sq_nonneg _) Z⟩
  obtain ⟨W,hw,hW,hi⟩ := haar_lift X Z' T measurable_const (sq_nonneg c)
    (show c ^ 2 = c / 2 * (2 * c) by ring) (show M - 2 * ν = -ν + M - ν by ring) he N
  have hint (k : L) (x y) := hi _ (mul_nonneg (apply_nonneg P.p x) (apply_nonneg P.r y))
    (t k) (fun h ↦ A (k,h) x y)
    ((P.meas x y).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (fun h ↦ by rw [mul_one]; exact P.bound (k,h) x y)
  have hl (k : L) (x y) : B (R.left k x) y = ∫ h, A (k,h) x y ∂dh := by
    rw [hB]
    exact integral_congr_ae (Filter.Eventually.of_forall fun h ↦ (R.first k h x y).symm)
  have adj (k : L) : Pairing.Adjoint B (R.left k).toLinearMap (R.right k).toLinearMap := by
    intro x y
    rw [ContinuousLinearMap.coe_coe,hl,hB]
    exact integral_congr_ae (Filter.Eventually.of_forall fun h ↦ R.second k h x y)
  refine ⟨fun k x y ↦ (hint k x y).1,⟨fun k ↦
    ⟨(adj k).action,(adj k).continuous_action (R.left k).continuous⟩,
    fun _ _ ↦ rfl,quotientGauge B.ker P.p,quotientGauge B.flip.ker P.r,
    continuous_quotientGauge _ P.hp,continuous_quotientGauge _ P.hr,W,hw,hW,?_⟩,hl⟩
  intro k z w
  rw [mul_comm _ (W _),← mul_assoc]
  apply (adj k).bound (hw _).le
  intro x y
  rw [ContinuousLinearMap.coe_coe,hl]
  exact (hint k x y).2.2.trans_eq (by ring)

end BMSZ.Analysis
