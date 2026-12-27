import CombUnipotent.Analysis.PrincipalWittAN

/-! # The rank-one Cartan formula for the source of (10.4) -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Roots
open MeasureTheory MeasureTheory.Measure Real Set
open QuaternionicBoundary (line line_measurable)
open scoped ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {B K : Subgroup G} {D : Frame B K} (R : Roots D)

variable [MeasurableSpace B] [BorelSpace B] [LocallyCompactSpace B]
    [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (dk : Measure K) [dk.IsHaarMeasure] [IsProbabilityMeasure dk]
    (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]

def cartan : Cartan (n := 1) dg (source.jacobian (R.scale dk dg)) where
  coord g _ := R.radial g
  meas := source.measurable _
  formula f hf hf₀ := by
    let J : Coord 1 → ℝ := source.jacobian (R.scale dk dg)
    have hm : Measurable J := source.measurable _
    have hn (r : ℝ) (hr : r < 0) : line J r = 0 := by
      unfold line J RootDensity.Signature.jacobian
      apply indicator_of_notMem
      intro h
      exact (h.2 (0 : Fin 1)).elim (not_le.mpr hr) (fun e ↦ by cases e.1)
    have hp (r : ℝ) (hr : 0 ≤ r) :
        line J r = R.scale dk dg * (sinh r ^ 4 * sinh (2*r)) :=
      Principal.jacobian _ _ hr
    let F := fun r ↦ ENNReal.ofReal (line f r)
    have hF : Measurable F := (line_measurable hf).ennreal_ofReal
    have he : MeasurePreserving (fun t : Coord 1 ↦ t 0) volume volume :=
      volume_preserving_funUnique (Fin 1) ℝ
    have hu (t : Coord 1) : (fun _ : Fin 1 ↦ t 0) = t := by
      ext i
      rw [Subsingleton.elim i 0]
    have h₁ : (∫⁻ t, ENNReal.ofReal (f t * J t)) =
        ∫⁻ r : ℝ, ENNReal.ofReal (line f r * line J r) := by
      have hmk : Measurable (fun r ↦ ENNReal.ofReal (line f r * line J r)) :=
        ((line_measurable hf).mul (line_measurable hm)).ennreal_ofReal
      rw [← he.lintegral_comp hmk]
      apply lintegral_congr
      intro t
      simp only [line,hu]
    have h₂ : Measurable (fun r ↦ ENNReal.ofReal (sinh r^4*sinh (2*r)) * F r) :=
      (show Measurable (fun r ↦ ENNReal.ofReal (sinh r^4*sinh (2*r))) by
        simp only [sinh_eq]; fun_prop).mul hF
    change (∫⁻ g, F (R.radial g) ∂dg) = _
    rw [h₁,R.push dk dg F hF,← lintegral_const_mul _ h₂,
      ← lintegral_indicator measurableSet_Ici]
    apply lintegral_congr
    intro r
    by_cases hr : 0 ≤ r
    · rw [indicator_of_mem (show r ∈ Ici 0 from hr),hp r hr,mul_comm (line f r),
        ENNReal.ofReal_mul' (show 0 ≤ line f r from hf₀ _),
        ENNReal.ofReal_mul (R.scale_pos dk dg).le,mul_assoc]
    · rw [indicator_of_notMem (show r ∉ Ici 0 from hr),hn r (lt_of_not_ge hr),mul_zero,
        ENNReal.ofReal_zero]

theorem cartan_meas : Measurable (R.cartan dk dg).coord :=
  Measurable.of_eval fun _ ↦ R.radial_cont.measurable

end BMSZ.Analysis.Principal.Model.Roots
