import CombUnipotent.Analysis.MatrixIntegral
import CombUnipotent.Analysis.FormQuotient

/-! # Lemmas 6.11 and 7.3 and the translated bounds of Proposition 6.12 -/

noncomputable section
namespace BMSZ.Analysis
open Real MeasureTheory

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {G : Type*} [MeasurableSpace G] {dg : Measure G}
  {p : Seminorm ℂ E} {q : Seminorm ℂ F} {r : Seminorm ℂ U} {s : Seminorm ℂ V}
  {A : G → Pairing E U} {B : G → Pairing F V}
  {n m : ℕ} {c b ν ν' μ δ D N N' N'' : ℝ}
  {Ξ : Coord n → ℝ} {Ξ' J' W : Coord m → ℝ}

variable [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U] [TopologicalSpace V]

/-- (6.7) and uniform control for every translate, including t = 0. -/
theorem translated_integrals (X : Input c b ν' μ Ξ' J' W)
    (H : HC (c / 2) b ν Ξ) (T : Cartan dg J') (hw : Measurable W)
    (hb : 0 ≤ b) (hdim : b = c / 2 * δ) (hD : D = μ + N - ν') (hd : 0 < D)
    (N' : ℝ) (hp : Continuous p) (hr : Continuous r)
    (ha : CoeffBound A p r (W ∘ T.coord)) :
    ∃ L : Coord n → ℝ, (∀ t, 0 < L t) ∧ IsBounded c (N' - ν - loss δ D) Ξ L ∧
      ∀ t (B : G → Pairing F V) (hq : Continuous q) (hs : Continuous s),
      CoeffBound B q s (fun g ↦ exp (joint (c / 2) b N N' t (T.coord g))) →
      (∀ x y u v, AEStronglyMeasurable (fun g ↦ A g x u * B g y v) dg) →
      Nonempty (MatrixIntegral dg A B (tensorGauge hp hq) (tensorGauge hr hs) (L t)) := by
  obtain ⟨L, hl, hlb, hi⟩ := haar_lift X H T hw hb hdim hD hd N'
  refine ⟨L, hl, hlb, ?_⟩
  intro t B hq hs hB hm
  apply matrix_integral hp hq hr hs ha hB (fun g ↦ mul_nonneg (X.nonneg _) (exp_pos _).le) hm
  intro k hk f hf h
  have hfi := hi k hk t f hf (fun g ↦ (h g).trans_eq (by simp only [Function.comp_apply]; ring))
  exact ⟨hfi.1, hfi.2.1⟩

/-- The one-variable specialization has no loss in the convergence test. -/
theorem lemma_6_11 (X : Input c (c ^ 2) ν' μ Ξ' J' W)
    (T : Cartan dg J') (hw : Measurable W) (hd : ν' - N < μ)
    (hp : Continuous p) (hq : Continuous q) (hr : Continuous r) (hs : Continuous s)
    (ha : CoeffBound A p r (W ∘ T.coord))
    (hb : CoeffBound B q s (fun g ↦ exp (-(c / 2) * N * mass (T.coord g))))
    (hm : ∀ x y u v, AEStronglyMeasurable (fun g ↦ A g x u * B g y v) dg) :
    ∃ C : ℝ, 0 < C ∧ Nonempty
      (MatrixIntegral dg A B (tensorGauge hp hq) (tensorGauge hr hs) C) := by
  obtain ⟨L, hl, -, hi⟩ := translated_integrals (q := q) (s := s) X X.H T hw
    (sq_nonneg c) (show c ^ 2 = c / 2 * (2 * c) by ring)
    (show μ + N - ν' = μ + N - ν' from rfl) (by linarith) 0 hp hr ha
  refine ⟨L 0, hl 0, hi 0 B hq hs ?_ hm⟩
  simpa [joint, mixed, mass] using hb

/-- Lemma 7.3 on the restricted group. The measurability of the product
majorant holds, for instance, for the continuous radial bounds in (6.5). -/
theorem lemma_7_3 {J W₁ : Coord n → ℝ} {Ξ₂ W₂ : Coord (n + m) → ℝ}
    (T : Cartan dg J) (Y : Density (c / 2) b ν J) (hc : 0 < c)
    (H : HC (c / 2) b ν Ξ) (H' : HC (c / 2) b (ν + N'') Ξ₂)
    (h₁ : IsBounded c μ Ξ W₁) (h₂ : IsBounded c ν' Ξ₂ W₂)
    (u : ∀ t, 0 ≤ W₁ t) (v : ∀ t, 0 ≤ W₂ t) (hd : -N'' < μ + ν')
    (hw : Measurable fun g ↦ W₁ (T.coord g) * W₂ (pad m (T.coord g)))
    (hp : Continuous p) (hq : Continuous q) (hr : Continuous r) (hs : Continuous s)
    (ha : CoeffBound A p r (W₁ ∘ T.coord))
    (hb : CoeffBound B q s (fun g ↦ W₂ (pad m (T.coord g))))
    (hm : ∀ x y u v, AEStronglyMeasurable (fun g ↦ A g x u * B g y v) dg) :
    ∃ C : ℝ, 0 ≤ C ∧ Nonempty
      (MatrixIntegral dg A B (tensorGauge hp hq) (tensorGauge hr hs) C) := by
  let f := fun g ↦ W₁ (T.coord g) * W₂ (pad m (T.coord g))
  have hf (g) : 0 ≤ f g := mul_nonneg (u _) (v _)
  have he (g) : ‖(f g : ℂ)‖ = f g := by rw [Complex.norm_real, Real.norm_of_nonneg (hf _)]
  have hi := restricted_integral T Y hc H H' h₁ h₂ v hd (fun g ↦ (f g : ℂ))
    (Complex.continuous_ofReal.measurable.comp hw).aestronglyMeasurable zero_le_one
    (fun g ↦ by rw [he, one_mul])
  have hi' : Integrable f dg := by simpa only [he] using hi.norm
  exact ⟨_, integral_nonneg hf, matrix_integral_of_integrable hp hq hr hs ha hb hf hm hi'⟩

end BMSZ.Analysis
