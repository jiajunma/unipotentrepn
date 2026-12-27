import CombUnipotent.Analysis.SharpChamber

/-! # A translation obstruction to integrability on a cone -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar Real MeasureTheory
open scoped Classical

open scoped ENNReal

variable {X : Type*} [AddGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [MeasurableAdd X] {μ : Measure X} [μ.IsAddRightInvariant] [μ.IsOpenPosMeasure]

omit [IsTopologicalAddGroup X] in
theorem translated {f : X → ℝ} (hf : Measurable f) (v : X)
    (hm : ∀ x, f x ≤ f (x + v))
    {U : Set X} (hu : IsOpen U) (hn : U.Nonempty)
    (hp : ∀ x ∈ U, f x = 0 ∧ 0 < f (x + v)) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ∞ := by
  by_contra h
  have e : (fun x ↦ ENNReal.ofReal (f x)) =ᵐ[μ] (fun x ↦ ENNReal.ofReal (f (x+v))) := by
    apply ae_eq_of_ae_le_of_lintegral_le
    · exact Filter.Eventually.of_forall (fun x ↦ ENNReal.ofReal_le_ofReal (hm x))
    · exact h
    · exact (hf.ennreal_ofReal.comp (measurable_id.add_const v)).aemeasurable
    · exact (lintegral_add_right_eq_self (μ := μ) (fun x ↦ ENNReal.ofReal (f x)) v).le
  apply (hu.measure_pos μ hn).ne'
  refine measure_mono_null ?_ (ae_iff.mp e)
  intro x hx he
  obtain ⟨hz,hp⟩ := hp x hx
  exact (ENNReal.ofReal_pos.mpr hp).ne' (he.symm.trans (by simp [hz]))

theorem cone {f : X → ℝ} (hf : Measurable f) (v : X)
    {P Q : Set X} (hc : IsClosed P) (ho : IsOpen Q)
    (hz : ∀ x ∉ P, f x = 0) (hp : ∀ x ∈ Q, 0 < f x)
    (hm : ∀ x, f x ≤ f (x+v)) {p : X} (h₁ : p ∈ Q) (h₂ : p-v ∉ P) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ∞ := by
  apply translated hf v hm (hc.isOpen_compl.inter (ho.preimage (continuous_id.add_const v)))
  · exact ⟨p-v,h₂,show p-v+v ∈ Q by simpa⟩
  · exact fun x hx ↦ ⟨hz x hx.1,hp _ hx.2⟩

end BMSZ.Analysis.Sharp
