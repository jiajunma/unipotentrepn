import CombUnipotent.Theory.WavefrontVerticalProjection

/-! # Uniform smallness of the Levi argument for a common cutoff -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable (hp : Isotropic C P)

theorem diagonal_projection :
    ∃ D : ℝ, 0 < D ∧ ∀ x : Chart V, Block hp x → ∀ v : Vertical C P,
      ‖x‖ ≤ D * ‖act x v‖ := by
  obtain ⟨A,hA,ha⟩ := conjugation_comparison C P
  obtain ⟨B,hB,hb⟩ := vertical_projection hp
  refine ⟨A + B + 1,by positivity,fun x hx v ↦ ?_⟩
  have h : ‖x‖ ≤ ‖x + chart v.R‖ + ‖chart v.R‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (x + chart v.R) (chart v.R)
  nlinarith [ha x v,hb x hx v,norm_nonneg (act x v)]

theorem common_cutoff {c : Chart V → ℂ} (hc : c =ᶠ[𝓝 0] fun _ ↦ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Chart V, Block hp x → ∀ v : Vertical C P,
      ‖act x v‖ < δ → c (act x v) = c x := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp hc
  obtain ⟨D,hD,hd⟩ := diagonal_projection hp
  refine ⟨min r (r / D),by positivity,fun x hx v hv ↦ ?_⟩
  have e (z : Chart V) (hz : ‖z‖ < r) : c z = 1 :=
    h (show dist z 0 < r by simpa only [dist_zero_right] using hz)
  rw [e _ (lt_min_iff.mp hv).1,e x]
  exact (hd x hx v).trans_lt ((lt_div_iff₀' hD).mp (lt_min_iff.mp hv).2)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
