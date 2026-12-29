import CombUnipotent.Howe.FullProjection
import CombUnipotent.Analysis.IntegralCycleFamilyGlobalizationQuotient

/-!
# The source isotypic quotient as an action of the product

The common kernel of source maps is invariant under both commuting
actions. Neither its definition nor the induced action depends on
a contragredient or a choice of tensor decomposition.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Theory Theory.InducedUnitary Theory.WavefrontRow.Incidence Symplectic
open QuotientDual BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds

attribute [local instance] Two.model_poly

variable {S A : ClassicalGroup} (P : SchrödingerPair S A) (X : Action A.G)

theorem commute_factors (g : S.G) (h : A.G) (w : Model P.dim) :
    P.targetOperators g (P.sourceOperators h w) = P.sourceOperators h (P.targetOperators g w) := by
  let t : S.G × A.G →* (Model P.dim →L[ℂ] Model P.dim) := operators P.howePair.W
  change (t (g,1) * t (1,h)) w = (t (1,h) * t (g,1)) w
  rw [← map_mul,← map_mul]
  simp

theorem sourceKernel_stable (g : S.G × A.G) (w : Model P.dim)
    (hw : w ∈ P.sourceKernel X) : operators P.howePair.W g w ∈ P.sourceKernel X := by
  obtain ⟨g,h⟩ := g
  apply (P.mem_sourceKernel X _).mpr
  intro T
  let R : P.sourceMaps X := ⟨T.val.comp (P.targetOperators g),by
    intro k v
    rw [ContinuousLinearMap.comp_apply,commute_factors]
    exact T.prop k _⟩
  have he : operators P.howePair.W (g,h) w = P.sourceOperators h (P.targetOperators g w) := by
    let t : S.G × A.G →* (Model P.dim →L[ℂ] Model P.dim) := operators P.howePair.W
    change t (g,h) w = (t (1,h) * t (g,1)) w
    rw [← map_mul]
    simp
  have hz : T.val (P.targetOperators g w) = 0 := (P.mem_sourceKernel X w).mp hw R
  refine (congrArg T.val he).trans ((T.prop h (P.targetOperators g w)).trans ?_)
  rw [hz,map_zero]

def sourceQuotient : Action (S.G × A.G) := by
  have := P.sourceKernel_closed X
  have := polynormable_quotient (P.sourceKernel X)
  let t : S.G × A.G →* (Model P.dim →L[ℂ] Model P.dim) := operators P.howePair.W
  exact Germs.action (Globalization.quotient t (P.sourceKernel X) (P.sourceKernel_stable X))

def sourceProjection : P.howePair.W.V →L[ℂ] (P.sourceQuotient X).V :=
  (P.sourceKernel X).mkQL

theorem sourceProjection_intertwines :
    P.howePair.W.Intertwines (P.sourceQuotient X) (P.sourceProjection X) := fun _ _ ↦ rfl

theorem sourceProjection_onto : Function.Surjective (P.sourceProjection X) :=
  (P.sourceKernel X).mkQ_surjective

theorem sourceProjection_open : IsOpenMap (P.sourceProjection X) :=
  (P.sourceKernel X).isOpenMap_mkQ

theorem sourceProjection_kernel :
    (P.sourceProjection X).ker = P.sourceKernel X :=
  Submodule.ker_mkQ _

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
