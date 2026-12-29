import CombUnipotent.Analysis.NativeRallisDeckVacuum

/-! # The genuine projection commutes with both determinant tests -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open QuotientDual StarExact StarExact.Decay
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds
open BMSZ.Analysis.Positive Symplectic Heisenberg Symplectic.Two
open Moment.Cycle.Stabilizer.SquareRoot
open scoped Classical

attribute [local instance] Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient StarExact.full_smul StarExact.full_t2

variable {A S : ClassicalGroup} (P : SchrödingerPair S A)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [PolynormableSpace ℂ E] (π : A.G →* (E →L[ℂ] E))
  (γ : UnitaryCharacter A.G)

def TrivialOnKernel (γ : UnitaryCharacter A.G) :=
  ∀ g : A.G, A.native.defining.data.rep g = 1 → γ.val g = 1

theorem determinant_test {δ : Bool} (h : γ.val = choice A δ) : TrivialOnKernel γ := by
  intro g hg
  rw [h]
  cases δ
  · rfl
  change Fock.full (A.native.defining.data.rep g) = 1
  rw [hg,Fock.full_one]

theorem twist_projection (hγ : TrivialOnKernel γ) : projection (γ.twist π) = projection π := by
  unfold projection
  split
  next h =>
    have he : γ.twist π h.choose = π h.choose := by
      change γ.val h.choose • π h.choose = _
      rw [hγ _ h.choose_spec.2.1,one_smul]
    rw [he]
  rfl

theorem twist_project (d : A.CoverData) (g : A.G) (x : E) :
    project π (γ.twist π g x) = γ.twist (action d π) g (project π x) := by
  change project π (γ.val g • π g x) = γ.val g • action d π g (project π x)
  rw [map_smul,project_intertwines d]

theorem full_projection (hγ : TrivialOnKernel γ) (x : E) (v : Model P.dim) :
    (differences P.ω (γ.twist π)).mkQL (pureTensor (projection π x) v) =
      (differences P.ω (γ.twist π)).mkQL (pureTensor x v) := by
  obtain ⟨z⟩ := SchrödingerPair.deck_exists P.source
  have h := P.deck_tensor z (γ.twist π) x v
  rwa [average P z,twist_projection π γ hγ] at h

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
