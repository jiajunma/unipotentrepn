import CombUnipotent.Analysis.NativeRallisDeckKernel
import CombUnipotent.Analysis.NativeRallisDeckAlgebra

/-! # The genuine projection, including the trivial kernel -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open QuotientDual StarExact StarExact.Decay
open scoped Classical

variable {A : ClassicalGroup} (d : A.CoverData)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℂ E] (π : A.G →* (E →L[ℂ] E))

def Sign {A : ClassicalGroup} (z : A.G) : Prop :=
  A.sig.kind = .M ∧ A.native.defining.data.rep z = 1 ∧ z ≠ 1

def projection : E →L[ℂ] E :=
  if h : ∃ z : A.G, Sign z then (2 : ℂ)⁻¹ • (1 - π h.choose) else 1

theorem projection_trivial (h : ¬∃ z : A.G, Sign z) : projection π = 1 := by
  rw [projection, dite_eq_right h]

include d

theorem projection_apply {z : A.G} (h : Sign z) (x : E) :
    projection π x = (2 : ℂ)⁻¹ • (x - π z x) := by
  have e : ∃ t : A.G, Sign t := ⟨z,h⟩
  have he := e.choose_spec
  rw [projection,dite_eq_left e,unique d h.2.1 h.2.2 he.2.1 he.2.2]
  rfl

theorem sign_value {z : A.G} (h : Sign z) (x : E) :
    π z (projection π x) = -(projection π x) := by
  rw [projection_apply d π h]
  refine negative_range (π z).toLinearMap ?_ x
  intro y
  change π z (π z y) = y
  rw [← mul_apply_eq_comp, ← map_mul, square d h.2.1, map_one, one_apply_eq_self]

theorem projection_fixed (x : E) (h : ∀ z : A.G, Sign z → π z x = -x) :
    projection π x = x := by
  by_cases e : ∃ z : A.G, Sign z
  · obtain ⟨z,hz⟩ := e
    rw [projection_apply d π hz]
    exact negative_fixes (π z).toLinearMap x (h z hz)
  rw [projection_trivial π e,one_apply_eq_self]

theorem twice (x : E) : projection π (projection π x) = projection π x :=
  projection_fixed d π _ fun _ hz ↦ sign_value d π hz x

theorem equivariant (g : A.G) (x : E) :
    projection π (π g x) = π g (projection π x) := by
  by_cases e : ∃ z : A.G, Sign z
  · obtain ⟨z,hz⟩ := e
    rw [projection_apply d π hz,projection_apply d π hz]
    refine negative_natural (π z).toLinearMap (π g).toLinearMap ?_ x
    intro y
    change π z (π g y) = π g (π z y)
    rw [← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,← map_mul,(central d hz.2.1 g).eq]
  rw [projection_trivial π e,one_apply_eq_self,one_apply_eq_self]

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
