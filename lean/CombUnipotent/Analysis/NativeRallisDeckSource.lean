import CombUnipotent.Analysis.NativeRallisDeckComplement
import CombUnipotent.Analysis.NativeRallisDeckPairing
import CombUnipotent.Analysis.NativeRallisDeckSmooth
import CombUnipotent.Analysis.NativeRallisDeckVacuum

/-! # The genuine summand of a bounded Casselman--Wallach pair -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open QuotientDual StarExact StarExact.Decay
open scoped Classical

variable {A : ClassicalGroup} (d : A.CoverData)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℂ E] (π : A.G →* (E →L[ℂ] E))
  {H : Type} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [IsTopologicalAddGroup H]
  [ContinuousSMul ℂ H] (σ : A.G →* (H →L[ℂ] H)) (B : Pairing E H)

variable [T2Space E] [T2Space H] {π σ B}

theorem contragredient (c : Contragredient d π σ B) :
    Contragredient d (action d π) (action d σ) (pair π σ B) :=
  ⟨smooth d π c.left,smooth d σ c.right,paired d c.pairing⟩

theorem reduction {μ : ℝ} (c : Contragredient d π σ B)
    (h : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π B) :
    Contragredient d (action d π) (action d σ) (pair π σ B) ∧
    InductionStep.Genuine A.native.defining (action d π) ∧
    InductionStep.Genuine A.native.defining (action d σ) ∧
    Bounded A.native.geometry A.sig.kind.mult μ A.native.profile (action d π) (pair π σ B) :=
  ⟨contragredient d c, genuine d π, genuine d σ, bounded d h⟩

omit [T2Space E] [T2Space H] in
theorem convergence {ν N : ℝ}
    (h : Convergent A.native.geometry A.sig.kind.mult ν N A.native.profile π B) :
    Convergent A.native.geometry A.sig.kind.mult ν N A.native.profile
      (action d π) (pair π σ B) := by
  obtain ⟨μ,e,hb⟩ := h
  exact ⟨μ,e,bounded d hb⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
