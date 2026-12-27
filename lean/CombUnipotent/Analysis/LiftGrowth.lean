import CombUnipotent.Analysis.IntegralCoinvariants

/-! # The corrected growth estimate on the actual left and right radical quotients -/

noncomputable section
namespace BMSZ.Analysis
open Real MeasureTheory

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {G H : Type*} [MeasurableSpace G] {dg : Measure G}
  {A : G → Pairing E U} {B : G → Pairing F V}
  {p : Seminorm ℂ E} {q : Seminorm ℂ F} {r : Seminorm ℂ U} {s : Seminorm ℂ V}
  {n m : ℕ} {c b ν ν' μ δ D N N' N'' : ℝ}
  {Ξ : Coord n → ℝ} {Ξ' J' W : Coord m → ℝ}
variable [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U] [TopologicalSpace V]

/-- Definition 6.5 on the two sides of the reduced pairing, with a
specified action on the original space. -/
structure ReducedBound (D : Pairing E F) (L : H → E →L[ℂ] E)
    (t : H → Coord n) (c η : ℝ) (Ξ : Coord n → ℝ) where
  act : H → (E ⧸ D.ker) →L[ℂ] (E ⧸ D.ker)
  act_mk : ∀ h x, act h (D.ker.mkQ x) = D.ker.mkQ (L h x)
  P : Seminorm ℂ (E ⧸ D.ker)
  Q : Seminorm ℂ (F ⧸ D.flip.ker)
  hp : Continuous P
  hq : Continuous Q
  majorant : Coord n → ℝ
  pos : ∀ a, 0 < majorant a
  growth : IsBounded c η Ξ majorant
  estimate : ∀ h z w, ‖Pairing.reduce D (act h z) w‖ ≤ P z * Q w * majorant (t h)

namespace ReducedBound

variable {D₀ : Pairing E F} {L : H → E →L[ℂ] E} {t : H → Coord n} {η : ℝ}
  (Z : ReducedBound D₀ L t c η Ξ)

theorem act_one [One H] (hL : ∀ x, L 1 x = x) (z) : Z.act 1 z = z := by
  obtain ⟨x, rfl⟩ := D₀.ker.mkQ_surjective z
  rw [Z.act_mk, hL]

theorem act_mul [Mul H] (hL : ∀ g h x, L (g * h) x = L g (L h x))
    (g h z) : Z.act (g * h) z = Z.act g (Z.act h z) := by
  obtain ⟨x, rfl⟩ := D₀.ker.mkQ_surjective z
  rw [Z.act_mk, Z.act_mk, Z.act_mk, hL]

end ReducedBound

namespace MatrixIntegral

variable {P : Seminorm ℂ (CompletedTensor E F)} {Q : Seminorm ℂ (CompletedTensor U V)}
  {C : ℝ} (I : MatrixIntegral dg A B P Q C)

/-- Translation on the second factor after integration. -/
theorem translated_eq {B' : G → Pairing F V}
    {P' : Seminorm ℂ (CompletedTensor E F)} {Q' : Seminorm ℂ (CompletedTensor U V)}
    {C' : ℝ} (I' : MatrixIntegral dg A B' P' Q' C')
    (σ : F →L[ℂ] F) (h : ∀ g y v, B' g y v = B g (σ y) v) (z w) :
    I.form (CompletedTensor.map (ContinuousLinearMap.id ℂ E) σ z) w = I'.form z w := by
  have he := tensor_transport I.form I'.form I.continuous_form I'.continuous_form
    (ContinuousLinearMap.id ℂ E) σ (ContinuousLinearMap.id ℂ U) (ContinuousLinearMap.id ℂ V)
    (fun x y u v ↦ by simp only [I.formula, I'.formula, ContinuousLinearMap.id_apply, h])
  rw [CompletedTensor.map_id] at he
  exact he z w

/-- Proposition 6.12. The second translation is by the contragredient inverse.
The original integral and the translated integrals may use different estimates. -/
theorem proposition_6_12 (X : Input c b ν' μ Ξ' J' W)
    (Y : HC (c / 2) b ν Ξ) (T : Cartan dg J') (hw : Measurable W)
    (hb : 0 ≤ b) (hdim : b = c / 2 * δ) (hD : D = μ + N - ν') (hd : 0 < D)
    (hp : Continuous p) (hq : Continuous q) (hr : Continuous r) (hs : Continuous s)
    (ha : CoeffBound A p r (W ∘ T.coord))
    (σ : H → F →L[ℂ] F) (τ : H → V →L[ℂ] V) (t : H → Coord n)
    (hσ : ∀ k g y v, B g (σ k y) v = B g y (τ k v))
    (hB : ∀ k g y v, ‖B g (σ k y) v‖ ≤ q y * s v *
      exp (joint (c / 2) b N N' (t k) (T.coord g)))
    (hm : ∀ x y u v, AEStronglyMeasurable (fun g ↦ A g x u * B g y v) dg) :
    Nonempty (ReducedBound I.form
      (fun k ↦ CompletedTensor.map (ContinuousLinearMap.id ℂ E) (σ k))
      t c (N' - ν - loss δ D) Ξ) := by
  obtain ⟨L, hl, hL, hi⟩ := translated_integrals (q := q) (s := s)
    X Y T hw hb hdim hD hd N' hp hr ha
  let R := fun k ↦ CompletedTensor.map (ContinuousLinearMap.id ℂ E) (σ k)
  let S := fun k ↦ CompletedTensor.map (ContinuousLinearMap.id ℂ U) (τ k)
  have adj (k) : Pairing.Adjoint I.form (R k).toLinearMap (S k).toLinearMap :=
    tensor_adjoint _ I.continuous_form _ _ _ _ (fun x y u v ↦ by
      simp only [I.formula, ContinuousLinearMap.id_apply, hσ])
  let act := fun k ↦ (⟨(adj k).action, (adj k).continuous_action (R k).continuous⟩ :
    (CompletedTensor E F ⧸ I.form.ker) →L[ℂ] (CompletedTensor E F ⧸ I.form.ker))
  refine ⟨⟨act, fun _ _ ↦ rfl, quotientGauge I.form.ker (tensorGauge hp hq),
    quotientGauge I.form.flip.ker (tensorGauge hr hs),
    continuous_quotientGauge _ (continuous_tensorGauge hp hq),
    continuous_quotientGauge _ (continuous_tensorGauge hr hs), L, hl, hL, ?_⟩⟩
  intro k z w
  let B' := fun g ↦ (B g).comp (σ k).toLinearMap
  obtain ⟨I'⟩ := hi (t k) B' hq hs (hB k) (fun x y u v ↦ hm x (σ k y) u v)
  rw [mul_comm _ (L _), ← mul_assoc]
  apply (adj k).bound (hl _).le
  intro x y
  exact (congrArg norm (I.translated_eq I' (σ k) (fun _ _ _ ↦ rfl) x y)).le.trans
    (I'.estimate x y)

end MatrixIntegral
end BMSZ.Analysis
