import CombUnipotent.Theory.WavefrontTangentAlgebra
import CombUnipotent.Theory.WavefrontFourierPhases

/-! # The annihilator of the nilradical for the real trace pairing -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

theorem parabolic_zero {z r : Chart V}
    (hz : z ∈ parabolicLie C P) (hr : r ∈ realRadical C P) : tracePhase z r = 0 := by
  change (LinearMap.trace ℂ V (chart.symm z * chart.symm r)).re = 0
  rw [trace_zero_of_flag hz.1.skew hz.2 hr.1,Complex.zero_re]

theorem blocks_parabolic (hp : Isotropic C P) : realBlocks hp ≤ parabolicLie C P := by
  intro z hz
  refine ⟨hz.1,?_⟩
  obtain ⟨A,Y,h⟩ := hz.2
  rw [h]
  exact hp.diagonal_stable A Y

theorem radical_parabolic (C : ClassicalSpace V) (P : Submodule ℂ V) :
    realRadical C P ≤ parabolicLie C P := by
  intro z hz
  exact ⟨radical_lie hz,fun v hv ↦ by rw [hz.1.2.1 v hv];exact P.zero_mem⟩

theorem annihilator_split (hp : Isotropic C P) {z : Chart V} (hz : z ∈ realLie C)
    (he : ∀ r ∈ realRadical C P, tracePhase z r = 0) :
    z ∈ realBlocks hp ⊔ realRadical C P := by
  obtain ⟨⟨x,y,r⟩,h⟩ := (wittEquiv hp).surjective ⟨z,hz⟩
  have hh : x.val + y.val + cartanOnChart C r.val = z := congrArg Subtype.val h
  have hr : r.val = 0 := by
    by_contra h₀
    have hn := cartan_negative (radical_lie r.prop) h₀
    have ht := he _ r.prop
    rw [← hh] at ht
    simp only [map_add,LinearMap.add_apply,trace_zero_block hp x.prop r.prop,
      trace_zero_radical y.prop r.prop,zero_add] at ht
    exact hn.ne ht
  rw [hr,map_zero,add_zero] at hh
  exact Submodule.mem_sup.mpr ⟨_,x.prop,_,y.prop,hh⟩

theorem parabolic_split (hp : Isotropic C P) :
    parabolicLie C P = realBlocks hp ⊔ realRadical C P := by
  refine le_antisymm ?_ (sup_le (blocks_parabolic hp) (radical_parabolic C P))
  exact fun _ hz ↦ annihilator_split hp hz.1 (fun _ hr ↦ parabolic_zero hz hr)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
