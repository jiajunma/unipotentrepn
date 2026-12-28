import CombUnipotent.Theory.WavefrontLocalKError

/-! # An operator vanishing at the identity of the compact group -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

def blockOperator (U : Module.End ℂ V) (g : C.compactGroup) :
    Chart V →L[ℝ] Chart V :=
  matrixBilinear.flip (matrixMul (chart 1 - compactMatrix g⁻¹) (chart U)) +
    matrixBilinear (matrixMul (chart (1-U)) (chart 1 - compactMatrix g))

theorem blockOperator_continuous (C : ClassicalSpace V) (U : Module.End ℂ V) :
    Continuous (blockOperator (C := C) U) := by
  have h := (compact_embedding C).continuous
  unfold blockOperator
  exact (matrixBilinear.flip.continuous.comp ((matrixBilinear.flip (chart U)).continuous.comp
    (continuous_const.sub (h.comp continuous_inv)))).add
    (matrixBilinear.continuous.comp ((matrixBilinear (chart (1-U))).continuous.comp
    (continuous_const.sub h)))

theorem blockOperator_one (C : ClassicalSpace V) (U : Module.End ℂ V) :
    blockOperator (C := C) U 1 = 0 := by
  have he : compactMatrix (1 : C.compactGroup) = chart (1 : Module.End ℂ V) := rfl
  simp [blockOperator,he,matrixMul]

theorem blockOperator_apply (U D : Module.End ℂ V) (g : C.compactGroup) :
    blockOperator U g (chart D) =
      chart (D*((1-(g⁻¹).val.toLinearMap)*U) + ((1-U)*(1-g.val.toLinearMap))*D) := by
  change matrixMul (chart D) (matrixMul (chart 1 - compactMatrix g⁻¹) (chart U)) +
    matrixMul (matrixMul (chart (1-U)) (chart 1 - compactMatrix g)) (chart D) = _
  simp only [compactMatrix,← map_sub,matrixMul_apply,map_add]

theorem blockOperator_small (C : ClassicalSpace V) (U : Module.End ℂ V) :
    ∀ᶠ g : C.compactGroup in 𝓝 1, ∀ D : Module.End ℂ V,
      blockOperator U g (chart D) = chart (D+D) → D = 0 := by
  have hs : ∀ᶠ g : C.compactGroup in 𝓝 1, ‖blockOperator U g‖ < 2 :=
    (blockOperator_continuous C U).norm.continuousAt.eventually
      (gt_mem_nhds (by simp only [blockOperator_one,norm_zero]; norm_num))
  filter_upwards [hs] with g h D he
  by_contra hn
  have hne : chart D ≠ 0 := by simpa using hn
  have hl := ((blockOperator U g).le_opNorm (chart D)).trans_lt
    (mul_lt_mul_of_pos_right h (norm_pos_iff.mpr hne))
  rw [he,map_add,← two_smul ℝ,norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hl
  exact lt_irrefl _ hl

end BMSZ.Theory.WavefrontRow.Incidence.Germs
