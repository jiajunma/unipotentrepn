import CombUnipotent.Theory.WavefrontVerticalCompact
import CombUnipotent.Theory.WavefrontVerticalScale

/-! # Measurable identification of the two fibre variables -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel

def assembleVertical (p : C.compactGroup × realRadical C P) : Vertical C P :=
  ⟨p.1,chart.symm p.2.val,p.2.prop.1,p.2.prop.2⟩

def flattenVertical (v : Vertical C P) : C.compactGroup × realRadical C P :=
  ⟨v.k,⟨chart v.R,by
    change chart.symm (chart v.R) ∈ Levi.strict C P ∧ C.IsReal (chart.symm (chart v.R))
    rw [LinearEquiv.symm_apply_apply]
    exact ⟨v.strict,v.real⟩⟩⟩

theorem measurable_vertical :
    Measurable (fun v : Vertical C P ↦ (compactMatrix v.k,chart v.R)) :=
  comap_measurable _

def productVariables (C : ClassicalSpace V) (P : Submodule ℂ V) :
    (C.compactGroup × realRadical C P) ≃ᵐ Vertical C P where
  toFun := assembleVertical
  invFun := flattenVertical
  left_inv p := Prod.ext rfl (Subtype.ext (LinearEquiv.apply_symm_apply chart p.2.val))
  right_inv v := by
    cases v
    simp only [flattenVertical,assembleVertical,LinearEquiv.symm_apply_apply]
  measurable_toFun := by
    apply measurable_comap_iff.mpr
    change Measurable (fun p : C.compactGroup × realRadical C P ↦
      (compactMatrix p.1,chart (chart.symm p.2.val)))
    simp only [LinearEquiv.apply_symm_apply]
    exact ((compact_embedding C).continuous.measurable.comp measurable_fst).prodMk
      (measurable_subtypeVal.comp measurable_snd)
  measurable_invFun := by
    have hk : Measurable (fun v : Vertical C P ↦ v.k) :=
      ((compact_embedding C).measurableEmbedding (compact_range_closed C).measurableSet)
        |>.measurable_comp_iff.mp measurable_vertical.fst
    change Measurable (fun v : Vertical C P ↦ (v.k,(flattenVertical v).2))
    apply hk.prodMk
    apply measurable_comap_iff.mpr
    exact measurable_vertical.snd

theorem dilate_product (p : C.compactGroup × realRadical C P) (t : ℝ) :
    dilate t (productVariables C P p) = productVariables C P (p.1,t • p.2) := by
  change dilate t (assembleVertical p) = assembleVertical _
  simp only [dilate,assembleVertical,SetLike.val_smul,← Complex.coe_smul,map_smul]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
