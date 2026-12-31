import CombUnipotent.AC.ReesPartsCompact

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.Orbit BMSZ.Analysis BMSZ.Analysis.SectionTen
open StarExact QuotientDual InductionStep ClassicalGroup.RallisRange
open Moment Moment.Cycle.Stabilizer.FamilyBounds
open scoped Classical

variable {A : ClassicalGroup} (d : A.CoverData)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  (π : A.G →* (E →L[ℂ] E))

variable {F : Layers A.V E}

/-- Both projections preserve every degree of any good filtration. -/
theorem central_piece
    (hF : Layers.Good (A.native.paths d.finite) A.native.K.subtype π F)
    (n : ℕ) (x : E) (hx : x ∈ F.space n) :
    Deck.projection π x ∈ F.space n ∧
      x - Deck.projection π x ∈ F.space n := by
  by_cases h : ∃ z : A.G, Deck.Sign z
  · obtain ⟨z, hz⟩ := h
    have hzK : z ∈ A.native.K := kernel_mem_compact z hz.2.1
    have hπz : π z x ∈ F.space n := by
      simpa using hF.stable n (⟨z, hzK⟩ : A.native.K) x hx
    have hp : Deck.projection π x ∈ F.space n := by
      rw [Deck.projection_apply d π hz x]
      exact (F.space n).smul_mem _ ((F.space n).sub_mem hx hπz)
    exact ⟨hp, (F.space n).sub_mem hx hp⟩
  · have hp : Deck.projection π x = x := by
      rw [Deck.projection_trivial π h]
      simp
    rw [hp]
    exact ⟨hx, (F.space n).sub_mem hx hx⟩

end BMSZ.Theory.LeviExtension
