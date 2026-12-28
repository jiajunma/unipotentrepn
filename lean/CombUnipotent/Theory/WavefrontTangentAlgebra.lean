import CombUnipotent.Theory.WavefrontBranchMeasurable

/-! # The real parabolic Lie algebra and the orbit differential -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

def parabolicLie (C : ClassicalSpace V) (P : Submodule ℂ V) : Submodule ℝ (Chart V) where
  carrier := {x | x ∈ realLie C ∧ ∀ v ∈ P, chart.symm x v ∈ P}
  zero_mem' := ⟨(realLie C).zero_mem,fun v _ ↦ by simp⟩
  add_mem' := by
    intro x y hx hy
    refine ⟨(realLie C).add_mem hx.1 hy.1,fun v hv ↦ ?_⟩
    rw [map_add,LinearMap.add_apply]
    exact P.add_mem (hx.2 v hv) (hy.2 v hv)
  smul_mem' := by
    intro a x hx
    refine ⟨(realLie C).smul_mem a hx.1,fun v hv ↦ ?_⟩
    rw [← Complex.coe_smul,map_smul,LinearMap.smul_apply]
    exact P.smul_mem _ (hx.2 v hv)

def orbitDifferential (X : Module.End ℂ V) : Module.End ℝ (Chart V) where
  toFun z := chart (chart.symm z * X - X * chart.symm z)
  map_add' z w := by
    rw [map_add,add_mul,mul_add,← map_add]
    congr 1
    abel
  map_smul' a z := by
    rw [RingHom.id_apply,← Complex.coe_smul,← Complex.coe_smul,map_smul,smul_mul_assoc,
      mul_smul_comm,← smul_sub,map_smul]

theorem orbitDifferential_eval (X Z : Module.End ℂ V) :
    orbitDifferential X (chart Z) = chart (Z * X - X * Z) := by
  change chart (chart.symm (chart Z) * X - X * chart.symm (chart Z)) = _
  rw [LinearEquiv.symm_apply_apply]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
