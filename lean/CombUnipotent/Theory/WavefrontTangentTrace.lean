import CombUnipotent.Theory.WavefrontTangentAnnihilator
import CombUnipotent.Theory.WavefrontTangentLimit

/-! # The infinitesimal trace identity -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

theorem orbit_trace (X : Module.End ℂ V) (a b : Chart V) :
    tracePhase (orbitDifferential X a) b + tracePhase a (orbitDifferential X b) = 0 := by
  obtain ⟨A,rfl⟩ := chart.surjective a
  obtain ⟨B,rfl⟩ := chart.surjective b
  rw [orbitDifferential_eval,orbitDifferential_eval]
  change pairing _ _ + pairing _ _ = _
  simp only [pairing,LinearEquiv.symm_apply_apply,sub_mul,mul_sub,← mul_assoc,
    map_sub,Complex.sub_re]
  have h := LinearMap.trace_mul_comm (R := ℂ) X (A*B)
  rw [← mul_assoc] at h
  rw [h]
  abel

theorem centralizer_orthogonal (X : Module.End ℂ V) {z r : Chart V}
    (hz : orbitDifferential X z = 0) (hr : r ∈ parabolicImage C P X) :
    tracePhase z r = 0 := by
  obtain ⟨b,_,rfl⟩ := hr
  have h := orbit_trace X z b
  rwa [hz,map_zero,LinearMap.zero_apply,zero_add] at h

end BMSZ.Theory.WavefrontRow.Incidence.Germs
