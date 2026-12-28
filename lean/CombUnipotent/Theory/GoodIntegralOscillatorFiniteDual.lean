import CombUnipotent.Theory.GoodIntegralOscillatorCompactIntegral

/-! # Compact kernels give all left compact-finite tests on the real group -/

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

include ht in
theorem regular [BarrelledSpace ℂ W] {H : Positive.Form W}
    (h : Opposite.Pair.Regular R.dk (tests R.native.K) (t.comp R.native.K.subtype) H) :
    Opposite.Pair.Regular R.dg (functions R) t H := by
  intro f hf L
  obtain ⟨κ,hκ,he⟩ := reproduce hf
  obtain ⟨P,hP⟩ := continuous_dual hf t ht L
  obtain ⟨u,hu⟩ := h κ hκ P
  refine ⟨u,fun x ↦ ?_⟩
  rw [hu]
  have hc : Continuous fun g ↦ L (t g⁻¹ x) :=
    L.continuous.comp ((ht x).comp continuous_inv)
  rw [integral_reproduce hf hκ.1 he hc]
  simp only [MonoidHom.comp_apply,map_inv,hP,mul_inv_rev,map_mul]
  rfl

end Kernel
end Relation
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
