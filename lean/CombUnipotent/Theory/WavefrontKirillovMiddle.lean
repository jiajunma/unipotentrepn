import CombUnipotent.Theory.WavefrontKirillovForm

/-! # Real middle endomorphisms in the inducing Levi -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable (hp : Isotropic C P)

theorem middleOperator_eval (N : Module.End ℂ (middle C P)) :
    middleOperator hp (chart N) = chart (hp.diagonal 0 N) := by
  change chart (hp.diagonal 0 (chart.symm (chart N))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem middleOperator_block {x : Chart (middle C P)}
    (hx : x ∈ realLie hp.adapted.space) : middleOperator hp x ∈ realBlocks hp := by
  change RealElement C (chart.symm (chart (hp.diagonal 0 (chart.symm x)))) ∧
    ∃ A Y, chart.symm (chart (hp.diagonal 0 (chart.symm x))) = hp.diagonal A Y
  rw [LinearEquiv.symm_apply_apply]
  exact ⟨hp.diagonal_real hx,0,_,rfl⟩

theorem middleOperator_injective : Function.Injective (middleOperator hp) := by
  intro x y h
  obtain ⟨A,rfl⟩ := chart.surjective x
  obtain ⟨B,rfl⟩ := chart.surjective y
  rw [middleOperator_eval,middleOperator_eval] at h
  apply congrArg chart
  ext v
  rw [← hp.diagonal_middle 0 A,chart.injective h,hp.diagonal_middle]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
