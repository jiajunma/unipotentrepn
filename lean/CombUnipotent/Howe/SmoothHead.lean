import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryQuotient
import CombUnipotent.Howe.SmoothLift

/-! # Simple quotients and their labels -/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Theory.GoodIntegral.OscillatorChoice.Rallis

variable {G : Type} [Group G] {X Y Z : Action G}

theorem quotient_after (q : X.Quotient Y) (m : Action.Match Y Z) : X.Quotient Z := by
  obtain ⟨f,hf,hs,ho⟩ := q
  refine ⟨(equivalence m).toContinuousLinearMap.comp f,?_,
    (equivalence m).surjective.comp hs,(equivalence m).isOpenMap.comp ho⟩
  intro g x
  exact (congrArg (equivalence m) (hf g x)).trans (intertwines m g (f x))

theorem quotient_before (m : Action.Match X Y) (q : Y.Quotient Z) : X.Quotient Z := by
  obtain ⟨f,hf,hs,ho⟩ := q
  refine ⟨f.comp m.f,?_,hs.comp m.onto,ho.comp (equivalence m).isOpenMap⟩
  intro g x
  exact (congrArg f (m.intertwines g x)).trans (hf g (m.f x))

theorem quotient_nonzero (q : X.Quotient Y) (s : Y.Simple) : Nontrivial X.V := by
  obtain ⟨f,_,hs,_⟩ := q
  have := s.1
  exact hs.nontrivial

theorem maximal_exists {E : Type} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [T2Space E] {π : G →* (E →L[ℂ] E)} (h : ACC π) [Nontrivial E] :
    ∃ N : Invariant π, MaximalIn (whole π) N := by
  let T : Invariant π := ⟨⊥,by simp,
    fun _ x hx ↦ by rw [show x = 0 from hx,map_zero]; exact Submodule.zero_mem _⟩
  obtain ⟨N,_,hN⟩ := maximal_in h (show T < whole π from
    (show (⊥ : Submodule ℂ E) < ⊤ from bot_lt_top))
  exact ⟨N,hN⟩

theorem simple_factor {S : ClassicalGroup} {d : S.CoverData} {X : Action S.G}
    (a : CasselmanWallach d (operators X)) [Nontrivial X.V] :
    ∃ Y : Action S.G, CasselmanWallach d (operators Y) ∧ Y.Simple ∧ X.Quotient Y := by
  obtain ⟨N,hN⟩ := maximal_exists a.chains.1
  have q : X.Quotient (OrdinaryPair.head X N) := ⟨_,OrdinaryPair.equivariant X N,
    OrdinaryPair.onto X N,OrdinaryPair.openMap X N⟩
  exact ⟨_,smooth_quotient (d := d) a q,OrdinaryPair.simple_head X N hN,q⟩

end BMSZ.Howe.SmoothTower
