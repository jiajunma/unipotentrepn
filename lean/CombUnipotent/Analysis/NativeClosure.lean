import CombUnipotent.Analysis.NativePresentation
import CombUnipotent.Analysis.NativeRadicals
import CombUnipotent.Analysis.ThetaGood
import CombUnipotent.Analysis.ThetaLength

/-!
# Finite length and smooth closure of the full lift

The input may be reducible and the lift may vanish. The proof works
on the ordinary Hausdorff quotient before passage to any integral.
Transport gives closure for all open quotient presentations.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

open Theory Theory.InducedUnitary Theory.WavefrontRow.Incidence
open Symplectic BMSZ.Analysis.SectionTen.Moment

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)

/-- Harish-Chandra length of the ordinary full lift. The algebraic
submodules in the chain conditions need not be closed. -/
def ThetaLength : Prop :=
  ∀ X : Theory.Action A.G, CasselmanWallach P.source (operators X) →
    ∃ D : Differential (S.native.paths P.target.finite) (full P.ω (operators X)),
      HarishChandra.FiniteLength (π := full P.ω (operators X)) S.native.K.subtype D

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] {π : A.G →* (E →L[ℂ] E)}

theorem full_of_closure (h : P.HoweClosure) (a : CasselmanWallach P.source π) :
    CasselmanWallach P.target (full P.ω π) := by
  have := a.poly
  have := a.separated
  let X := Germs.action π
  let W := P.howePair.W
  have hh : P.howePair.Closed := h
  exact hh X a (GoodTower.diagonal X W)
    ⟨ContinuousLinearEquiv.refl ℂ _, fun g k x u ↦ (GoodTower.pure X W g k x u).symm⟩
    (P.fullObject π) (P.full_coinvariants π)

/-- Changing the tensor or quotient presentation costs no extra hypothesis. -/
theorem closure_iff_length : P.HoweClosure ↔ P.ThetaLength := by
  refine ⟨fun h X a ↦ (P.full_of_closure h a).length, ?_⟩
  intro h X hx F hi Y hy
  obtain ⟨i, hi⟩ := hi
  have a : CasselmanWallach P.source (operators X) := hx
  have := a.poly
  have := a.count
  have b : CasselmanWallach P.target (full P.ω (operators X)) :=
    ⟨P.full_smooth (operators X), h X a⟩
  obtain ⟨e, he⟩ := P.full_presentation X F i hi Y hy
  exact b.transport (σ := operators Y) e he

/-- The full lift has finite length on its compact finite vectors at every rank. -/
theorem full_length (a : CasselmanWallach P.source π) :
    ∃ D : Differential (S.native.paths P.target.finite) (full P.ω π),
      HarishChandra.FiniteLength (π := full P.ω π) S.native.K.subtype D := by
  have := a.poly
  have := a.count
  obtain ⟨D,hs,hacc⟩ := P.full_ascending_of_good a
  exact ⟨D,(P.full_smooth π).finiteLength P.target D
    (P.full_admissible_of_good a) hs hacc⟩

theorem thetaLength : P.ThetaLength := fun _ h ↦ P.full_length h

/-- JAMS, §3.4, p. 20, for all presentations on the specified covers. -/
theorem howeClosure : P.HoweClosure := P.closure_iff_length.mpr P.thetaLength

theorem full_casselmanWallach (a : CasselmanWallach P.source π) :
    CasselmanWallach P.target (full P.ω π) :=
  P.full_of_closure P.howeClosure a

theorem howeData_closed (Q : GoodCoinvariant.Pair) (hq : Q ∈ P.howeData.howePairs) :
    Q.Closed := by
  rw [(P.howe_scope Q).mp hq]
  exact P.howeClosure

/-- The former registry entry needs no assumption on the other pairs in the scope. -/
theorem registered_length {D : LocalData} (_hp : P.howePair ∈ D.howePairs) : P.ThetaLength :=
  P.thetaLength

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
