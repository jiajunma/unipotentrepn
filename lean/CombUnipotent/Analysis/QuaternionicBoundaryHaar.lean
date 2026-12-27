import CombUnipotent.Analysis.QuaternionicBoundary

/-!
# The double Haar integral at the quaternionic boundary

The radial pushforward is derived by testing the stated Cartan formula on
indicators. The hypotheses on compact phases are kept apart from that formula.
-/

noncomputable section
namespace BMSZ.Analysis.QuaternionicBoundary
open MeasureTheory Real Set Filter

variable {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
  {dg : Measure G} {dh : Measure H} {C B : ℝ}

def radialMeasure (J : Coord 1 → ℝ) := volume.withDensity (fun x ↦ ENNReal.ofReal (line J x))

/-- In rank one, the Cartan formula pushes Haar measure to the density on ℝ.
Measurability of the coordinate map is needed for the pushforward. -/
theorem line_preserving {J : Coord 1 → ℝ} (T : Cartan dg J) (hT : Measurable T.coord) :
    MeasurePreserving (fun g ↦ T.coord g 0) dg (radialMeasure J) := by
  have ht : Measurable (fun g ↦ T.coord g 0) := (measurable_pi_apply (0 : Fin 1)).comp hT
  refine ⟨ht,?_⟩
  ext S hS
  let f := S.indicator (fun _ ↦ (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator hS
  have he : MeasurePreserving (fun t : Coord 1 ↦ t 0) volume volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  have hp (t : Coord 1) : line J (t 0) = J t := by
    unfold line
    congr 1
    ext i
    rw [Subsingleton.elim i 0]
  have hi := T.formula (fun t ↦ f (t 0)) (hf.comp he.measurable)
    (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  rw [Measure.map_apply ht hS,radialMeasure,withDensity_apply _ hS]
  calc
    _ = ∫⁻ g, ENNReal.ofReal (f (T.coord g 0)) ∂dg := by
      rw [← lintegral_indicator_one (hS.preimage ht)]
      apply lintegral_congr
      intro g
      by_cases h : T.coord g 0 ∈ S <;> simp [f,h]
    _ = ∫⁻ t, ENNReal.ofReal (f (t 0) * J t) := hi
    _ = ∫⁻ r, ENNReal.ofReal (f r * line J r) := by
      have hk : Measurable (fun r ↦ ENNReal.ofReal (f r * line J r)) :=
        (hf.mul (line_measurable T.meas)).ennreal_ofReal
      rw [← he.lintegral_comp hk]
      simp only [hp]
    _ = _ := by
      rw [← lintegral_indicator hS]
      apply lintegral_congr
      intro r
      by_cases h : r ∈ S <;> simp [f,h]

/-- The product of the two radial measures gives the exact divergent integral,
including both normalizations. -/
theorem radial_top (hC : 0 < C) (hB : 0 < B) :
    (∫⁻ x, ENNReal.ofReal (profile x)
      ∂(radialMeasure (middle.jacobian C)).prod (radialMeasure (outside.jacobian B))) = ⊤ := by
  have hm := (line_measurable (middle.measurable C)).ennreal_ofReal
  have ho := (line_measurable (outside.measurable B)).ennreal_ofReal
  have hw : Measurable (fun x : ℝ × ℝ ↦ ENNReal.ofReal (line (middle.jacobian C) x.1) *
      ENNReal.ofReal (line (outside.jacobian B) x.2)) :=
    (hm.comp measurable_fst).mul (ho.comp measurable_snd)
  unfold radialMeasure
  rw [prod_withDensity hm ho,← Measure.volume_eq_prod,
    lintegral_withDensity_eq_lintegral_mul _
      hw
      profile_continuous.measurable.ennreal_ofReal]
  have he (x : ℝ × ℝ) :
      ENNReal.ofReal (line (middle.jacobian C) x.1) *
          ENNReal.ofReal (line (outside.jacobian B) x.2) * ENNReal.ofReal (profile x) =
        ENNReal.ofReal (radial C B x) := by
    have he₁ : 0 ≤ line (middle.jacobian C) x.1 := (middle.density hC).nonneg _
    have he₂ : 0 ≤ line (outside.jacobian B) x.2 := (outside.density hB).nonneg _
    rw [radial,ENNReal.ofReal_mul (mul_nonneg he₁ he₂),ENNReal.ofReal_mul he₁]
  simp only [Pi.mul_apply,he]
  by_contra h
  have hi := (lintegral_ofReal_ne_top_iff_integrable (radial_measurable C B).aestronglyMeasurable
    (Eventually.of_forall (radial_nonneg hC hB))).mp h
  exact radial_diverges hC hB hi.integrableOn

variable [SFinite dg] [SFinite dh]
  (T : Cartan (n := 1) dg (middle.jacobian C)) (U : Cartan (n := 1) dh (outside.jacobian B))

theorem haar_top (hC : 0 < C) (hB : 0 < B)
    (hT : Measurable T.coord) (hU : Measurable U.coord) :
    (∫⁻ p, ENNReal.ofReal (profile (T.coord p.1 0,U.coord p.2 0)) ∂dg.prod dh) = ⊤ := by
  have hp := (line_preserving T hT).prod (line_preserving U hU)
  exact (hp.lintegral_comp profile_continuous.measurable.ennreal_ofReal).trans (radial_top hC hB)

/-- Absolute convergence of (7.8) fails for any coefficient with this modulus.
The two compact phases may vary independently with both group variables. -/
theorem haar_diverges (hC : 0 < C) (hB : 0 < B)
    (hT : Measurable T.coord) (hU : Measurable U.coord)
    {V : Type*} [NormedAddCommGroup V] (F : G × H → V)
    (hF : ∀ g y, ‖F (g,y)‖ = profile (T.coord g 0,U.coord y 0)) :
    ¬ Integrable F (dg.prod dh) := by
  intro hi
  have hf := (hasFiniteIntegral_iff_norm F).mp hi.hasFiniteIntegral
  have he : (fun p ↦ ‖F p‖) = fun p ↦ profile (T.coord p.1 0,U.coord p.2 0) :=
    funext fun p ↦ hF p.1 p.2
  simp only [show ∀ p, ‖F p‖ = profile (T.coord p.1 0,U.coord p.2 0) from congrFun he,
    haar_top T U hC hB hT hU,lt_self_iff_false] at hf

end BMSZ.Analysis.QuaternionicBoundary
