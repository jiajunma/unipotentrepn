import CombUnipotent.Analysis.NativeRallisDeckProjection
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent

/-! # The genuine representation as a closed direct summand -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open QuotientDual StarExact StarExact.Decay
open scoped Classical

variable {A : ClassicalGroup} (d : A.CoverData)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℂ E] (π : A.G →* (E →L[ℂ] E))

abbrev space := (projection π).range

abbrev project := (projection π).rangeRestrict

abbrev inc := (space π).subtypeL

include d

theorem idempotent : IsIdempotentElem (projection π) :=
  ContinuousLinearMap.ext fun x ↦ twice d π x

theorem closed [T1Space E] : IsClosed (space π : Set E) :=
  ContinuousLinearMap.IsIdempotentElem.isClosed_range (idempotent d π)

theorem mem {x : E} : x ∈ space π ↔ projection π x = x :=
  LinearMap.IsIdempotentElem.mem_range_iff (ContinuousLinearMap.IsIdempotentElem.toLinearMap (idempotent d π))

theorem retract (x : space π) : project π (inc π x) = x :=
  Subtype.ext ((mem d π).mp x.prop)

theorem stable (g : A.G) (x : E) (hx : x ∈ space π) : π g x ∈ space π := by
  rw [mem d π,equivariant d π,(mem d π).mp hx]

def action : A.G →* (space π →L[ℂ] space π) :=
  restricted π (space π) (stable d π)

theorem genuine : InductionStep.Genuine A.native.defining (action d π) := by
  intro hm z hz hn x
  apply Subtype.ext
  change π z x.val = -x.val
  have e := sign_value d π (z := z) ⟨hm,hz,hn⟩ x.val
  rwa [(mem d π).mp x.prop] at e

theorem project_intertwines (g : A.G) (x : E) :
    project π (π g x) = action d π g (project π x) :=
  Subtype.ext (equivariant d π g x)

theorem universal {V : Type} [AddCommGroup V] [Module ℂ V]
    (L : E →ₗ[ℂ] V) (h : ∀ z : A.G, Sign z → ∀ x, L (π z x) = -L x) (x : E) :
    L (projection π x) = L x := by
  by_cases e : ∃ z : A.G, Sign z
  · obtain ⟨z,hz⟩ := e
    rw [projection_apply d π hz]
    exact negative_factor (π z).toLinearMap L (h z hz) x
  rw [projection_trivial π e, one_apply_eq_self]

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
