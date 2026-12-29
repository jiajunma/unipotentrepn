import CombUnipotent.Analysis.NativePresentation
import CombUnipotent.Analysis.NativeRadicals

/-!
# Reduction of the registered closure statement to algebraic length

For the pair of actual covers in (6.7), smoothness of the full lift is
already a theorem. The remaining assertion of [How89] is stated on its
compact finite vectors. This is the obligation tracked in issue 26.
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

/-- The sole registered theorem in the smooth-duality step is closure
for this particular pair of covers and this particular oscillator. -/
theorem registered_length {D : LocalData} [LocalAssumptions D]
    (hp : P.howePair ∈ D.howePairs) : P.ThetaLength :=
  P.closure_iff_length.mp (LocalAssumptions.howeClosure _ hp)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
