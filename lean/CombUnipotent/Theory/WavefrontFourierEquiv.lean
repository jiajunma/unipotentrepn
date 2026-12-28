import CombUnipotent.Theory.WavefrontFourierSum

/-! # Witt coordinates as a real linear homeomorphism -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical SchwartzMap ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable (hp : Isotropic C P)

theorem wittSum_surjective : Function.Surjective (wittSum hp) := by
  rintro ⟨x,hx⟩
  obtain ⟨D,X,Y,hD,hX,hY,e⟩ := split_real hp (T := chart.symm x) hx
  refine ⟨(⟨_,hD⟩,⟨_,hX⟩,⟨_,hY⟩),Subtype.ext ?_⟩
  change chart D + chart X + cartanOnChart C (chart Y) = x
  rw [cartan_chart,← map_add,← map_add,← e,LinearEquiv.apply_symm_apply]

def wittEquiv : WittVariables hp ≃L[ℝ] realLie C :=
  (LinearEquiv.ofBijective (wittSum hp)
    ⟨wittSum_injective hp,wittSum_surjective hp⟩).toContinuousLinearEquiv

theorem wittEquiv_apply (p : WittVariables hp) :
    (wittEquiv hp p).val = p.1.val + p.2.1.val + cartanOnChart C p.2.2.val := rfl

theorem witt_rank :
    finrank ℝ (realLie C) = finrank ℝ (realBlocks hp) + 2 * radicalDimension C P := by
  rw [← (wittEquiv hp).toLinearEquiv.finrank_eq]
  simp only [WittVariables,finrank_prod,radicalDimension,two_mul]

theorem witt_phase (p : WittVariables hp) (x : realBlocks hp) (y : realRadical C P) :
    tracePhase (wittEquiv hp p).val (x.val + y.val) =
      tracePhase p.1.val x.val + tracePhase (cartanOnChart C p.2.2.val) y.val := by
  have h₁ : tracePhase p.2.1.val x.val = 0 :=
    (pairing_symmetric _ _).trans (trace_zero_block hp x.prop p.2.1.prop)
  have h₂ : tracePhase (cartanOnChart C p.2.2.val) x.val = 0 := by
    rw [cartan_trace]
    exact (pairing_symmetric _ _).trans (trace_zero_block hp (cartan_block hp x.prop) p.2.2.prop)
  simp only [wittEquiv_apply,map_add,LinearMap.add_apply,h₁,h₂,trace_zero_block hp p.1.prop y.prop,
    trace_zero_radical p.2.1.prop y.prop,zero_add,add_zero]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
