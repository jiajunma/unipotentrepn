import CombUnipotent.Howe.DualConjugate

/-!
# Simplicity under complex conjugation on the fixed covering group
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Contragredient
open Theory Theory.InducedUnitary
open SectionTen.Moment.Cycle.Stabilizer.FamilyBounds Bar

variable {A : ClassicalGroup} {d : A.CoverData} {X : Action A.G}

theorem conjugate_simple (c : CasselmanWallach d (operators X)) (h : X.Simple) :
    (conjugateRep c).Simple := by
  refine ⟨show Nontrivial (Bar X.V) from h.1,?_⟩
  intro U hu hk
  let W : Submodule ℂ X.V := U.comap (toBar (E := X.V)).toLinearMap
  have hw : IsClosed (W : Set X.V) := hu.preimage (toBar (E := X.V)).continuous
  have hi : ∀ g x, x ∈ W → X.act g x ∈ W :=
    fun g x hx ↦ hk g (toBar x) hx
  rcases h.2 W hw hi with e|e
  · left
    apply eq_bot_iff.mpr
    intro y hy
    have hm : ofBar (show Bar X.V from y) ∈ W := hy
    rw [e] at hm
    exact hm
  right
  apply eq_top_iff.mpr
  intro y _
  change ofBar (show Bar X.V from y) ∈ W
  rw [e]
  exact Submodule.mem_top

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Contragredient
