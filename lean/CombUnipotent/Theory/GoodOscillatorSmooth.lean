import CombUnipotent.Theory.GoodOscillatorGenerator

/-! # Weak differentiation on all Schwartz tests -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

variable {l : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] {C : ClassicalSpace E}
    {D : Adapted C l} (P : Line D)
variable [FiniteDimensional ℂ E] (d : ℂ)
open MeasureTheory

private theorem orbit_derivative {u : Model l} (h : Derives P d u) (v : Model l) (s : ℝ) :
    HasDerivAt (fun t ↦ Heisenberg.pairing ((P.move t).op u) v)
      (Heisenberg.pairing ((P.move s).op (generator P d u)) v) s := by
  have he : HasDerivAt (fun t ↦ Heisenberg.pairing ((P.move (s+t)).op u) v)
      (Heisenberg.pairing ((P.move s).op (generator P d u)) v) (s-s) := by
    simp only [sub_self,P.add,P.move_pair _ _ s]
    exact h _
  simpa only [add_sub_cancel] using he.comp_sub_const s s

theorem orbit_integral (hd : Dense {u | Derives P d u}) (v : Model l) (t : ℝ) (u : Model l) :
    Heisenberg.pairing ((P.move t).op u) v - Heisenberg.pairing u v =
      ∫ s in (0:ℝ)..t, Heisenberg.pairing ((P.move s).op (generator P d u)) v := by
  have hc : Continuous (fun w : Model l × ℝ ↦
      Heisenberg.pairing ((P.move w.2).op (generator P d w.1)) v) := by
    simp only [P.move_pair,pairing_wave]
    exact (wave_cont.comp ((P.strong v).comp continuous_snd.neg)).inner
      (wave_cont.comp ((generator_cont P d).comp continuous_fst))
  have hi : Continuous fun x ↦ ∫ s in (0:ℝ)..t,
      Heisenberg.pairing ((P.move s).op (generator P d x)) v :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun x s ↦ Heisenberg.pairing ((P.move s).op (generator P d x)) v)
      hc continuous_const
  refine hd.induction ?_ (isClosed_eq ?_ hi) u
  · intro w hw
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := t) (fun s _ ↦ orbit_derivative P d hw v s)
      ((hc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 t)
    rwa [P.one,eq_comm] at he
  simp only [pairing_wave]
  exact (continuous_const.inner (wave_cont.comp (P.move t).op.continuous)).sub
    (continuous_const.inner wave_cont)

theorem integral (hd : Dense {u | Derives P d u}) (u : Model l) (L : Model l →L[ℂ] ℂ)
    (t : ℝ) :
    L ((P.move t).op u) = (∫ s in (0:ℝ)..t, L ((P.move s).op (generator P d u))) + L u := by
  obtain ⟨y,hy⟩ := integrate _ (P.strong (generator P d u)) t
  have he : (P.move t).op u - u = y := by
    apply pairing_eq
    intro v
    have ht := hy (pairCLM v)
    simp only [pairCLM_apply] at ht
    rw [ht,← orbit_integral P d hd]
    simp only [pairing_wave,map_sub,inner_sub_right]
  rw [← hy,← he,map_sub,sub_add_cancel]

theorem test (hd : Dense {u | Derives P d u}) (u : Model l) (L : Model l →L[ℂ] ℂ) :
    HasDerivAt (fun t ↦ L ((P.move t).op u)) (L (generator P d u)) 0 := by
  have hc := L.continuous.comp (P.strong (generator P d u))
  have h := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  simp only [integral P d hd u L]
  simpa only [Function.comp_def,P.one] using h.add_const (L u)

open Analysis.SectionTen.Moment
variable {ι V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Fintype ι]
    {A : ClassicalSpace W} {B : ClassicalSpace V} {hd : A.IsHoweDual B}
    {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
    {F : Adapted (A.howeSpace B hd) l}
    (R : Fock.Oscillator A B β) (hi : LinearMap.ker β = ⊥)
    (ho : LinearMap.range β = A.polarization B) (T : Line F)

include R hi ho in
theorem weak (hh : ∀ t, Diagonal (T.move t)) :
    ∃ Z : Model l →L[ℂ] Model l, ∀ u (L : Model l →L[ℂ] ℂ),
      HasDerivAt (fun t ↦ L ((T.move t).op u)) (L (Z u)) 0 := by
  obtain ⟨c,hc⟩ := scalar_derivative R hi ho T hh
  exact ⟨⟨generator T c,generator_cont T c⟩, test T c (dense c R hi ho T hh hc)⟩

end BMSZ.Theory.GoodOscillator
