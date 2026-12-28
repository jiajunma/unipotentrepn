import CombUnipotent.Theory.WavefrontKirillovMiddle

/-! # The middle inclusion preserves the real trace pairing -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable (hp : Isotropic C P)

theorem middleOperator_range (N : Module.End ℂ (middle C P)) (x : V) :
    hp.diagonal 0 N x ∈ middle C P := by
  have h₀ (w) : hp.partnerEnd 0 w = 0 := by
    apply hp.wittData.dual
    intro u
    rw [hp.partner_end]
    simp
  obtain ⟨p,rfl⟩ := hp.coordinates.surjective x
  rw [hp.diagonal_apply,h₀,hp.coordinates_apply]
  simp

theorem middleOperator_trace (M N : Module.End ℂ (middle C P)) :
    LinearMap.trace ℂ V (hp.diagonal 0 M * hp.diagonal 0 N) =
      LinearMap.trace ℂ (middle C P) (M * N) := by
  let f := (hp.diagonal 0 M * hp.diagonal 0 N).codRestrict (middle C P)
    (fun v ↦ middleOperator_range hp M (hp.diagonal 0 N v))
  let g := (middle C P).subtype
  have h : f ∘ₗ g = M * N := by
    ext v
    change hp.diagonal 0 M (hp.diagonal 0 N v) = _
    rw [hp.diagonal_middle,hp.diagonal_middle]
    rfl
  exact (LinearMap.trace_comp_comm' f g).trans (congrArg _ h)

theorem middleOperator_phase (x y : Chart (middle C P)) :
    tracePhase (middleOperator hp x) (middleOperator hp y) = tracePhase x y := by
  obtain ⟨M,rfl⟩ := chart.surjective x
  obtain ⟨N,rfl⟩ := chart.surjective y
  rw [middleOperator_eval,middleOperator_eval]
  change pairing _ _ = pairing _ _
  simp only [pairing,LinearEquiv.symm_apply_apply,middleOperator_trace]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
