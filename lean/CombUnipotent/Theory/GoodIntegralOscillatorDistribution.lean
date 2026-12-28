import CombUnipotent.Theory.GoodIntegralOscillatorFiniteLeft

/-! # A compactly supported convolution of a continuous functional -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Filter Topology

namespace Relation

open scoped Pointwise
attribute [local instance] locally σfinite

variable {R : ClassicalGroup}

namespace Kernel

variable {f : R.G → ℂ} (hf : f ∈ functions R)
  {W : Type*} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  (t : R.G →* (W →L[ℂ] W))
  (ht : ∀ x, Continuous fun g ↦ t g x)
  (L : W →L[ℂ] ℂ)

include hf ht in
theorem continuous_dual [BarrelledSpace ℂ W] :
    ∃ F : W →L[ℂ] ℂ, ∀ x, F x = ∫ g, f g * L (t g⁻¹ x) ∂R.dg := by
  let Φ (g : R.G) := f g • L.comp (t g⁻¹)
  have hc (x : W) : Continuous fun g ↦ Φ g x :=
    hf.1.mul (L.continuous.comp ((ht x).comp continuous_inv))
  have hs (x : W) : HasCompactSupport fun g ↦ Φ g x :=
    hf.2.1.mul_right (f' := fun g ↦ L (t g⁻¹ x))
  have hi (x : W) : Integrable (fun g ↦ Φ g x) R.dg :=
    (hc x).integrable_of_hasCompactSupport (hs x)
  have : IsFiniteMeasure (R.dg.restrict (tsupport f)) :=
    isFiniteMeasure_restrict.mpr hf.2.1.isCompact.measure_lt_top.ne
  have hh := OpenCell.Induction.Packing.continuous_integral (ds := R.dg.restrict (tsupport f))
    Φ (fun x ↦ (hc x).aestronglyMeasurable) (fun _ ↦ 1) (fun _ ↦ one_pos)
    (integrable_const _) (by
      intro x
      simp only [one_mul]
      exact (hs x).exists_bound_of_continuous (hc x))
  let F : W →L[ℂ] ℂ := {
    toFun := fun x ↦ ∫ g, Φ g x ∂R.dg
    map_add' := by
      intro x y
      simp only [map_add,integral_add (hi x) (hi y)]
    map_smul' := by
      intro a x
      simp only [map_smul,smul_eq_mul,integral_const_mul,RingHom.id_apply]
    cont := by
      apply hh.congr
      intro x
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro g hg
      have he := image_eq_zero_of_notMem_tsupport hg
      simp [Φ,he] }
  exact ⟨F,fun _ ↦ rfl⟩

end Kernel
end Relation
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
