import CombUnipotent.Analysis.NativeRallisDeckSpace
import CombUnipotent.Analysis.NativeRallisDeckSeparation

/-! # The component killed by genuine linear maps -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open QuotientDual StarExact StarExact.Decay
open scoped Classical

variable {A : ClassicalGroup} (d : A.CoverData)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℂ E] (π : A.G →* (E →L[ℂ] E))

include d

theorem projection_zero_iff {z : A.G} (h : Sign z) (x : E) :
    projection π x = 0 ↔ π z x = x := by
  rw [projection_apply d π h]
  exact negative_zero (π z).toLinearMap x

theorem remainder {z : A.G} (h : Sign z) (x : E) :
    π z (x - projection π x) = x - projection π x := by
  rw [projection_apply d π h]
  refine positive_remainder (π z).toLinearMap ?_ x
  intro y
  change π z (π z y) = y
  rw [← mul_apply_eq_comp,← map_mul,square d h.2.1,map_one,one_apply_eq_self]

theorem signed_iff {z : A.G} (h : Sign z) (x : E) :
    x ∈ space π ↔ π z x = -x := by
  rw [mem d π]
  refine ⟨fun e ↦ ?_,fun e ↦ ?_⟩
  · have u := sign_value d π h x
    rwa [e] at u
  rw [projection_apply d π h]
  exact negative_fixes (π z).toLinearMap x e

theorem decompose {z : A.G} (h : Sign z) (x : E) :
    ∃! y : E, π z y = -y ∧ π z (x - y) = x - y := by
  refine ⟨projection π x, ⟨sign_value d π h x, remainder d π h x⟩, ?_⟩
  rintro y ⟨hy,hx⟩
  have e := (projection_zero_iff d π h _).mpr hx
  rw [map_sub,(mem d π).mp ((signed_iff d π h y).mpr hy)] at e
  exact (sub_eq_zero.mp e).symm

theorem zero_summand_iff {z : A.G} (h : Sign z) :
    space π = ⊥ ↔ ∀ x, π z x = x := by
  constructor
  · intro e x
    apply (projection_zero_iff d π h x).mp
    have m : projection π x ∈ space π := (project π x).prop
    rwa [e, Submodule.mem_bot] at m
  intro e
  apply eq_bot_iff.mpr
  intro x hx
  exact ((mem d π).mp hx).symm.trans ((projection_zero_iff d π h x).mpr (e x))

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
