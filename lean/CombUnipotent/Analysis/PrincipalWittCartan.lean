import CombUnipotent.Analysis.PrincipalWittPush

/-!
# Cartan records of the two rank-one groups of Proposition 7.4
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Plane.Data
open MeasureTheory MeasureTheory.Measure Real Set Polar QuaternionicBoundary
open scoped ENNReal

variable {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {B K : Subgroup G} (D : Data B K d)
    [MeasurableSpace B] [BorelSpace B] [LocallyCompactSpace B]
    [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (dk : Measure K) [dk.IsHaarMeasure] [IsProbabilityMeasure dk]
    (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]

def cartan {J : Coord 1 → ℝ} (hd : d = 1 ∨ d = 3) (hm : Measurable J)
    (hp : ∀ r : ℝ, 0 ≤ r → line J r = D.scale dk dg * sinh (2*r)^d)
    (hn : ∀ r : ℝ, r < 0 → line J r = 0) : Cartan dg J where
  coord g _ := D.radial g
  meas := hm
  formula f hf hf₀ := by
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
      rw [line,line,hu]
    have h₂ : Measurable (fun r ↦ ENNReal.ofReal (sinh (2*r)^d) * F r) :=
      (show Measurable (fun r ↦ ENNReal.ofReal (sinh (2*r)^d)) by
        simp only [sinh_eq]; fun_prop).mul hF
    change (∫⁻ g, F (D.radial g) ∂dg) = _
    rw [h₁,D.push dk dg hd F hF,← lintegral_const_mul _ h₂,
      ← lintegral_indicator measurableSet_Ici]
    apply lintegral_congr
    intro r
    by_cases hr : 0 ≤ r
    · rw [indicator_of_mem (show r ∈ Ici 0 from hr),hp r hr,mul_comm (line f r),
        ENNReal.ofReal_mul' (show 0 ≤ line f r from hf₀ _),
        ENNReal.ofReal_mul (D.scale_pos dk dg).le,mul_assoc]
    · rw [indicator_of_notMem (show r ∉ Ici 0 from hr),hn r (lt_of_not_ge hr),mul_zero,
        ENNReal.ofReal_zero]

def outer (A : Data B K 1) : Cartan (n := 1) dg (outside.jacobian (A.scale dk dg)) :=
  A.cartan dk dg (.inl rfl) (outside.measurable _) (by
    intro r hr
    rw [outside_jacobian _ r hr,pow_one]) (by
    intro r hr
    unfold line RootDensity.Signature.jacobian
    apply indicator_of_notMem
    intro h
    exact (h.2 (0 : Fin 1)).elim (not_le.mpr hr) (fun e ↦ by cases e.1))

def inner (A : Data B K 3) : Cartan (n := 1) dg (QuaternionicBoundary.middle.jacobian (A.scale dk dg)) :=
  A.cartan dk dg (.inr rfl) (QuaternionicBoundary.middle.measurable _) (middle_jacobian _) (by
    intro r hr
    unfold line RootDensity.Signature.jacobian
    apply indicator_of_notMem
    intro h
    exact (h.2 (0 : Fin 1)).elim (not_le.mpr hr) (fun e ↦ by cases e.1))

theorem outer_meas (A : Data B K 1) : Measurable (outer dk dg A).coord :=
  Measurable.of_eval fun _ ↦ A.radial_cont.measurable

theorem inner_meas (A : Data B K 3) : Measurable (inner dk dg A).coord :=
  Measurable.of_eval fun _ ↦ A.radial_cont.measurable

end BMSZ.Analysis.Principal.Model.Plane.Data
