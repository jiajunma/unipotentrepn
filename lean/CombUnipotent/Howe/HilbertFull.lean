import CombUnipotent.Howe.HilbertCompletion

/-!
# Both conventions for the full smooth theta quotient

These assertions include vanishing lifts and reducible source modules.
The ordinary full lift uses the source as written. In the occurrence
convention the smooth dual of the source enters the coinvariants.
-/

noncomputable section
namespace BMSZ.Howe.HilbertOrbit
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.InducedUnitary Analysis.OpenCell.Closure RallisRange.SourceNorms
open CompactJet
open scoped Classical InnerProductSpace

variable {S : ClassicalGroup} {d : S.CoverData} {X Y : Action S.G}

theorem recovery (a : CasselmanWallach d (operators X)) :
    Nonempty (Completion (S := S) X) ∧
    ∀ (c : Completion (S := S) X) (A : CartanAxes S.space S.sig),
      locus c.act (axes d A) = Set.range c.j ∧ locus c.act allLines = Set.range c.j ∧
      ∃ v : a.smoothDual.V →L⋆[ℂ] c.H, (∀ x y, a.dualEvaluation x y = ⟪v y,c.j x⟫_ℂ) ∧
        Function.Injective v ∧ DenseRange v ∧
        locus (inverseAdjoint c.act) (axes d A) = Set.range v ∧
        locus (inverseAdjoint c.act) allLines = Set.range v := by
  refine ⟨Completion.exists_completion a,fun c A ↦ ?_⟩
  obtain ⟨v,⟨hv,hi,hd,_,h₁,h₂,h₃,h₄⟩,_⟩ := c.canonical a A
  exact ⟨h₁,h₂,v,hv,hi,hd,h₃,h₄⟩

variable {T : ClassicalGroup} (P : SchrödingerPair T S)
  (a : CasselmanWallach P.source (operators X))

theorem full_recovery :
    letI := a.poly
    let F := P.fullObject (operators X)
    let h := P.fullProjection_cw X a
    Nonempty (Completion (S := T) F) ∧
    ∀ (c : Completion (S := T) F) (A : CartanAxes T.space T.sig),
      locus c.act (axes P.target A) = Set.range c.j ∧ locus c.act allLines = Set.range c.j ∧
      ∃ v : h.smoothDual.V →L⋆[ℂ] c.H, (∀ x y, h.dualEvaluation x y = ⟪v y,c.j x⟫_ℂ) ∧
        Function.Injective v ∧ DenseRange v ∧
        locus (inverseAdjoint c.act) (axes P.target A) = Set.range v ∧
        locus (inverseAdjoint c.act) allLines = Set.range v := by
  have := a.poly
  exact recovery (P.fullProjection_cw X a)

theorem occurrence_recovery :
    let F := P.sourceLift a
    let h := P.sourceLift_cw a
    Nonempty (Completion (S := T) F) ∧
    ∀ (c : Completion (S := T) F) (A : CartanAxes T.space T.sig),
      locus c.act (axes P.target A) = Set.range c.j ∧ locus c.act allLines = Set.range c.j ∧
      ∃ v : h.smoothDual.V →L⋆[ℂ] c.H, (∀ x y, h.dualEvaluation x y = ⟪v y,c.j x⟫_ℂ) ∧
        Function.Injective v ∧ DenseRange v ∧
        locus (inverseAdjoint c.act) (axes P.target A) = Set.range v ∧
        locus (inverseAdjoint c.act) allLines = Set.range v :=
  recovery (P.sourceLift_cw a)

end BMSZ.Howe.HilbertOrbit
