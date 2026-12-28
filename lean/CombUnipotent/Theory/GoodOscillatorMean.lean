import CombUnipotent.Theory.GoodOscillatorProjection

/-! # Averaging one orbit to recover its scalar derivative -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

variable {l : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] {C : ClassicalSpace E}
    {D : Adapted C l} (P : Line D)
open MeasureTheory OpenCell.Frechet
attribute [local instance] Two.model_poly

theorem integrate (f : ℝ → Model l) (hf : Continuous f) (t : ℝ) :
    ∃ y, ∀ L : Model l →L[ℂ] ℂ, L y = ∫ s in (0:ℝ)..t, L (f s) := by
  have : (uniformity (Model l)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  have hs (a b : ℝ) : SummableIn (volume.restrict (Set.Ioc a b)) f :=
    SummableIn.of_bound hf.stronglyMeasurable fun p hp ↦
      ⟨fun s ↦ p (f s),(hp.comp hf).integrableOn_Ioc,fun _ ↦ le_rfl⟩
  refine ⟨(hs 0 t).integral - (hs t 0).integral,fun L ↦ ?_⟩
  rw [map_sub,((hs 0 t).represents L).2,((hs t 0).represents L).2]
  rfl

theorem test_mean (a : ℝ) :
    ∃ w : Model l, ∀ t : ℝ, Heisenberg.pairing ((P.move t).op (Vacuum.vector l)) w =
      ∫ s in (0:ℝ)..a, P.scalar (s+t) := by
  let v := Vacuum.vector l
  obtain ⟨w, hw⟩ := integrate (fun s ↦ (P.move (-s)).op v)
    ((P.strong v).comp continuous_neg) a
  refine ⟨w, fun t ↦ ?_⟩
  have h := hw (pairCLM ((P.move t).op v))
  have hc := congrArg (starRingEnd ℂ) h
  simp only [pairCLM_apply,pairing_wave,intervalIntegral,map_sub,← integral_conj,
    inner_conj_symm] at hc
  rw [show (fun s ↦ P.scalar (s+t)) =
    (fun s ↦ Heisenberg.pairing ((P.move t).op v) ((P.move (-s)).op v)) by
      funext s
      rw [Line.scalar,P.add,P.move_pair _ _ s]]
  simp only [pairing_wave,intervalIntegral]
  exact hc

theorem test_regular :
    ∃ w : Model l, Heisenberg.pairing (Vacuum.vector l) w ≠ 0 ∧
      ∃ z, HasDerivAt (fun t ↦ Heisenberg.pairing ((P.move t).op (Vacuum.vector l)) w) z 0 := by
  let F := fun t ↦ ∫ s in (0:ℝ)..t, P.scalar s
  have hd (s : ℝ) : HasDerivAt F (P.scalar s) s :=
    intervalIntegral.integral_hasDerivAt_right (P.scalar_cont.intervalIntegrable 0 s)
      P.scalar_cont.stronglyMeasurable.stronglyMeasurableAtFilter P.scalar_cont.continuousAt
  have ha : ∃ a, F a ≠ 0 := by
    by_contra! h
    have h' : F = (fun _ ↦ (0 : ℂ)) := funext h
    have h₀ := hd 0
    rw [h', P.scalar_zero] at h₀
    exact one_ne_zero (h₀.unique (hasDerivAt_const _ _))
  obtain ⟨a, ha⟩ := ha
  obtain ⟨w,hw⟩ := test_mean P a
  refine ⟨w,?_,P.scalar (a+0) - P.scalar 0,?_⟩
  · specialize hw 0
    simp only [P.one,add_zero] at hw
    rwa [hw]
  have he (t : ℝ) : (∫ s in (0:ℝ)..a, P.scalar (s+t)) = F (a+t) - F t := by
    rw [intervalIntegral.integral_comp_add_right,zero_add,eq_sub_iff_add_eq,add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals (P.scalar_cont.intervalIntegrable _ _)
      (P.scalar_cont.intervalIntegrable _ _)
  simp only [hw,he]
  exact ((hd _).comp_const_add a 0).sub (hd 0)

open Analysis.SectionTen.Moment
variable {ι V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Fintype ι]
    {A : ClassicalSpace W} {B : ClassicalSpace V} {hd : A.IsHoweDual B}
    {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
    {F : Adapted (A.howeSpace B hd) l}
    (R : Fock.Oscillator A B β) (hi : LinearMap.ker β = ⊥)
    (ho : LinearMap.range β = A.polarization B) (T : Line F)

include R hi ho in
theorem scalar_derivative (hh : ∀ t, Diagonal (T.move t)) :
    ∃ d : ℂ, HasDerivAt T.scalar d 0 := by
  obtain ⟨w,hw,z,hz⟩ := test_regular T
  have he (t : ℝ) : T.scalar t = (Heisenberg.pairing ((T.move t).op (Vacuum.vector l)) w -
      Heisenberg.pairing (residual T t) w) / Heisenberg.pairing (Vacuum.vector l) w := by
    apply (eq_div_iff hw).mpr
    simp only [residual,pairing_wave,map_sub,inner_sub_right,map_smul,inner_smul_right,
      sub_sub_cancel]
  refine ⟨(z - Heisenberg.pairing (projection T) w) / Heisenberg.pairing (Vacuum.vector l) w, ?_⟩
  rw [show T.scalar = _ from funext he]
  exact (hz.sub (projected R hi ho T hh w)).div_const
    (Heisenberg.pairing (Vacuum.vector l) w)

end BMSZ.Theory.GoodOscillator
