import CombUnipotent.Theory.GoodDifferentialQuotient

/-! # The differentiated full theta lift -/

noncomputable section

namespace BMSZ.Theory.GoodDifferential
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD

attribute [local instance] Analysis.CompletedTensor.polynormable Analysis.Symplectic.Two.model_poly

variable {S A : Stage} {l : ℕ} (Ω : Oscillator (S.G × A.G) l)
  {w : S.R →ₐ[ℂ] Module.End ℂ (Model l)}
  (e : InductionStep.Compatible S.dirs (Analysis.Symplectic.target Ω).act w)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [PolynormableSpace ℂ E] (π : A.G →* (E →L[ℂ] E))

theorem product :
    InductionStep.Compatible S.dirs ((Analysis.Symplectic.target Ω).onTensor E) (tensor e E) :=
  derivative e E (fun _ ↦ rfl)

def lift : S.R →ₐ[ℂ] Module.End ℂ (LiftSpace Ω π) :=
  induced (product Ω e) (differences Ω π) (Analysis.StarExact.relations_closed _)
    (fun g _ hx ↦ (Analysis.Symplectic.target Ω).stable (⇑π)
      (Analysis.Symplectic.source Ω) (Analysis.Symplectic.commutes Ω) g hx)

theorem compatible :
    InductionStep.Compatible S.dirs (Analysis.Symplectic.full Ω π) (lift Ω e π) :=
  quotient (product Ω e) _ _ _ _ (fun _ _ ↦ rfl)

theorem on_class (a : S.R) (x : E) (y : Model l) :
    lift Ω e π a (tensorClass Ω π x y) = tensorClass Ω π x (w a y) :=
  congrArg (differences Ω π).mkQ (pure e E a x y)

theorem unique (u : S.R →ₐ[ℂ] Module.End ℂ (LiftSpace Ω π))
    (h : InductionStep.Compatible S.dirs (Analysis.Symplectic.full Ω π) u) :
    u = lift Ω e π := by
  have : SeparatingDual ℂ (CompletedTensor E (Model l) ⧸
      Target.rel (⇑π) (Analysis.Symplectic.source Ω)) := separates_full Ω π
  exact h.unique (compatible Ω e π)

end BMSZ.Theory.GoodDifferential
