import CombUnipotent.Analysis.IntegralFockPathDense

/-! # Recovering weak Schwartz derivatives from a Gaussian coefficient -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
open Module Finset Symplectic Heisenberg Real
open scoped Classical InnerProductSpace
open Complex (I)

variable {l : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] {C : ClassicalSpace E}

open Filter Topology
variable [FiniteDimensional ℂ E] {D : Adapted C l}

namespace Line
variable (P : Line D)

open MeasureTheory OpenCell.Frechet
attribute [local instance] Two.model_poly

omit [FiniteDimensional ℂ E] in
theorem move_pair (u v : Model l) (t : ℝ) :
    Heisenberg.pairing ((P.move t).op u) v = Heisenberg.pairing u ((P.move (-t)).op v) := by
  rw [← (P.move (-t)).iso,← P.add,neg_add_cancel,P.one]

theorem orbit_derivative {u : Model l} (h : P.Derives u) (v : Model l) (s : ℝ) :
    HasDerivAt (fun t ↦ Heisenberg.pairing ((P.move t).op u) v)
      (Heisenberg.pairing ((P.move s).op (quad D P.Z u)) v) s := by
  have he : HasDerivAt (fun t ↦ Heisenberg.pairing ((P.move (s+t)).op u) v)
      (Heisenberg.pairing ((P.move s).op (quad D P.Z u)) v) (s-s) := by
    simp only [sub_self,P.add,P.move_pair _ _ s]
    exact h _
  simpa only [add_sub_cancel] using he.comp_sub_const s s

theorem orbit_integral (hd : Dense {u | P.Derives u}) (v : Model l) (t : ℝ) (u : Model l) :
    Heisenberg.pairing ((P.move t).op u) v - Heisenberg.pairing u v =
      ∫ s in (0:ℝ)..t, Heisenberg.pairing ((P.move s).op (quad D P.Z u)) v := by
  have hc : Continuous (fun w : Model l × ℝ ↦
      Heisenberg.pairing ((P.move w.2).op (quad D P.Z w.1)) v) := by
    simp only [P.move_pair,pairing_wave]
    exact (wave_cont.comp ((P.strong v).comp continuous_snd.neg)).inner
      (wave_cont.comp ((quad_continuous D P.Z).comp continuous_fst))
  have hi : Continuous fun x ↦ ∫ s in (0:ℝ)..t,
      Heisenberg.pairing ((P.move s).op (quad D P.Z x)) v :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun x s ↦ Heisenberg.pairing ((P.move s).op (quad D P.Z x)) v)
      hc continuous_const
  refine hd.induction ?_ (isClosed_eq ?_ hi) u
  · intro w hw
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := t) (fun s _ ↦ P.orbit_derivative hw v s)
      ((hc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 t)
    rwa [P.one,eq_comm] at he
  simp only [pairing_wave]
  exact (continuous_const.inner (wave_cont.comp (P.move t).op.continuous)).sub
    (continuous_const.inner wave_cont)

private theorem integrate (f : ℝ → Model l) (hf : Continuous f) (t : ℝ) :
    ∃ y, ∀ L : Model l →L[ℂ] ℂ, L y = ∫ s in (0:ℝ)..t, L (f s) := by
  have : (uniformity (Model l)).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have hs (a b : ℝ) : SummableIn (volume.restrict (Set.Ioc a b)) f :=
    SummableIn.of_bound hf.stronglyMeasurable fun p hp ↦
      ⟨fun s ↦ p (f s),(hp.comp hf).integrableOn_Ioc,fun _ ↦ le_rfl⟩
  refine ⟨(hs 0 t).integral - (hs t 0).integral,fun L ↦ ?_⟩
  rw [map_sub,((hs 0 t).represents L).2,((hs t 0).represents L).2]
  rfl

theorem integral (hd : Dense {u | P.Derives u}) (u : Model l) (L : Model l →L[ℂ] ℂ)
    (t : ℝ) :
    L ((P.move t).op u) = (∫ s in (0:ℝ)..t, L ((P.move s).op (quad D P.Z u))) + L u := by
  obtain ⟨y,hy⟩ := integrate _ (P.strong (quad D P.Z u)) t
  have he : (P.move t).op u - u = y := by
    apply pairing_eq
    intro v
    have ht := hy (pairCLM v)
    simp only [pairCLM_apply] at ht
    rw [ht,← P.orbit_integral hd]
    simp only [pairing_wave,map_sub,inner_sub_right]
  rw [← hy,← he,map_sub,sub_add_cancel]

theorem test (hd : Dense {u | P.Derives u}) (u : Model l) (L : Model l →L[ℂ] ℂ) :
    HasDerivAt (fun t ↦ L ((P.move t).op u)) (L (quad D P.Z u)) 0 := by
  have hc := L.continuous.comp (P.strong (quad D P.Z u))
  have h := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  simp only [P.integral hd u L]
  simpa only [Function.comp_def,P.one] using h.add_const (L u)


variable {ι V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Fintype ι]
  {P₁ : ClassicalSpace W} {Q₁ : ClassicalSpace V} {hd : P₁.IsHoweDual Q₁}
  {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {B : Adapted (P₁.howeSpace Q₁ hd) l}
  (R : Fock.Oscillator P₁ Q₁ β)
  (hi : LinearMap.ker β = ⊥) (ho : LinearMap.range β = P₁.polarization Q₁)
  {A : Line B}

include R hi ho in
theorem normalized_test (ha : A.Normalized) (u : Model l) (L : Model l →L[ℂ] ℂ) :
    HasDerivAt (fun t ↦ L ((A.move t).op u))
      (L (Quantization.quantize (P₁.howeSpace Q₁ hd) (op B) A.Z u)) 0 :=
  A.test (dense_derives R hi ho ha) u L

end Line
end BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
