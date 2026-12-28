import CombUnipotent.Theory.WavefrontBranchInverse
import CombUnipotent.Theory.WavefrontFourierBlocks

/-! # Borel measurability of the incidence map on every branch -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

def middleOperator (hp : Isotropic C P) : Chart (middle C P) →ₗ[ℂ] Chart V where
  toFun := middlePoint hp
  map_add' x y := by
    unfold middlePoint
    rw [map_add,← chart.map_add,diagonal_add,add_zero]
  map_smul' a x := by
    unfold middlePoint
    rw [map_smul,RingHom.id_apply,← chart.map_smul,diagonal_scalar,smul_zero]

theorem base_coordinates (hp : Isotropic C P) (p : Domain C P) :
    base hp p = matrixMul (matrixMul (compactMatrix p.2.k)
      (middleOperator hp p.1 + chart p.2.R)) (adjointMatrix C (compactMatrix p.2.k)) := by
  rw [← show act (middlePoint hp p.1) p.2 = base hp p by
    simp only [act,middlePoint,base,LinearEquiv.symm_apply_apply]]
  exact act_coordinates _ _

theorem base_measurable (hp : Isotropic C P) : Measurable (base hp) := by
  have h : Measurable (fun p : Domain C P ↦ (compactMatrix p.2.k,chart p.2.R)) :=
    measurable_vertical.comp measurable_snd
  have hm : Measurable (fun p : Domain C P ↦ middleOperator hp p.1) :=
    (middleOperator hp).continuous_of_finiteDimensional.measurable.comp measurable_fst
  have h₁ := matrixMul_continuous.measurable.comp (h.fst.prodMk (hm.add h.snd))
  have h₂ := (adjointMatrix C).continuous_of_finiteDimensional.measurable.comp h.fst
  have hf := matrixMul_continuous.measurable.comp (h₁.prodMk h₂)
  change Measurable (fun p : Domain C P ↦ base hp p)
  simpa only [base_coordinates,Function.comp_def,Function.uncurry,Pi.add_apply] using hf

attribute [local instance] flagTopology
attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel

theorem mark_measurable {A : Set (Submodule ℂ V)} (ha : IsOpen A) :
    MeasurableSet {p : Domain C P | mark p ∈ A} := by
  have he : Measurable (fun p : Domain C P ↦ p.2.k) :=
    measurable_fst.comp ((productVariables C P).symm.measurable.comp measurable_snd)
  exact he (ha.preimage (compact_flag_continuous C P)).measurableSet

theorem piece_measurable (hp : Isotropic C P)
    {A : Set (Submodule ℂ V)} {O : Set (Chart V)} (ha : IsOpen A) (ho : IsOpen O) :
    MeasurableSet (piece hp A O) :=
  (mark_measurable ha).inter (base_measurable hp ho.measurableSet)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
