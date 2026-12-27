import CombUnipotent.Theory.QuotientKernel
import CombUnipotent.Theory.ActionMatch
import CombUnipotent.Theory.GoodTowerAtlas

/-! # Transport exact sequences to chosen smooth representatives -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

namespace UnitaryLift.ShortExact
open GoodTower
variable {G : Type} [Group G] {U X X' Y Y' : Action G}

def across (e : ShortExact U X Y) (a : Action.Match X X') (b : Action.Match Y Y') :
    ShortExact U X' Y' where
  i := a.f.comp e.i
  q := b.f.comp (e.q.comp (equivalence a).symm.toContinuousLinearMap)
  inc g x := by
    simp only [ContinuousLinearMap.comp_apply,e.inc g x,a.intertwines g _]
  proj g x := by
    obtain ⟨v,rfl⟩ := (equivalence a).surjective x
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ← intertwines a,(equivalence a).symm_apply_apply,e.proj g v,b.intertwines g _]
  closed := (equivalence a).toHomeomorph.isClosedEmbedding.comp e.closed
  openMap := (equivalence b).toHomeomorph.isOpenMap.comp
    (e.openMap.comp (equivalence a).symm.toHomeomorph.isOpenMap)
  onto := b.onto.comp (e.onto.comp (equivalence a).symm.surjective)
  exactness := by
    ext x
    obtain ⟨v,rfl⟩ := (equivalence a).surjective x
    change b.f (e.q ((equivalence a).symm (equivalence a v))) = 0 ↔
      ∃ u, a.f (e.i u) = a.f v
    rw [(equivalence a).symm_apply_apply,← map_zero b.f,b.top.injective.eq_iff]
    change v ∈ LinearMap.ker e.q.toLinearMap ↔ _
    rw [e.exactness]
    simp only [LinearMap.mem_range,ContinuousLinearMap.coe_coe,a.top.injective.eq_iff]

end UnitaryLift.ShortExact

end BMSZ.Theory
