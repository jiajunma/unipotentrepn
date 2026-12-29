import CombUnipotent.Howe.FullLaws
import CombUnipotent.Analysis.NativeClosure

/-!
# Open surjections and closed images on full lifts

Openness and surjectivity on completed tensor products pass to the
Hausdorff coinvariants. The closed image theorem is applied separately
to a general intertwining operator on the resulting smooth objects.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Symplectic Heisenberg QuotientDual
open scoped Classical
attribute [local instance] Two.model_poly CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient StarExact.full_t2 StarExact.full_smul

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)
  {E F : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (F →L[ℂ] F)}
  (f : E →L[ℂ] F) (hf : ∀ g x, f (π g x) = σ g (f x))

theorem tensorMap_open [PolynormableSpace ℂ E] [FirstCountableTopology E]
    [ContinuousConstSMul ℂ F] (h : Function.Surjective f) (ho : IsOpenMap f) :
    IsOpenMap (P.tensorMap f) ∧ Function.Surjective (P.tensorMap f) :=
  CompletedTensor.map_open_surjective f (ContinuousLinearMap.id ℂ (Model P.dim))
    h Function.surjective_id ho IsOpenMap.id

theorem fullMap_open [PolynormableSpace ℂ E] [FirstCountableTopology E]
    [ContinuousConstSMul ℂ F] (h : Function.Surjective f) (ho : IsOpenMap f) :
    IsOpenMap (P.fullMap f hf) ∧ Function.Surjective (P.fullMap f hf) := by
  obtain ⟨ht,hs⟩ := P.tensorMap_open f h ho
  let N := differences P.ω π
  let M := differences P.ω σ
  refine ⟨IsOpenMap.of_comp N.continuous_mkQ N.mkQ_surjective ?_,fun y ↦ ?_⟩
  · exact M.isOpenMap_mkQ.comp ht
  obtain ⟨v,rfl⟩ := M.mkQ_surjective y
  obtain ⟨u,rfl⟩ := hs v
  exact ⟨N.mkQ u,rfl⟩

variable (a : CasselmanWallach P.source π) (b : CasselmanWallach P.source σ)
include a b

theorem fullMap_closed : IsClosed (Set.range (P.fullMap f hf)) :=
  closed_image P.target (P.full_casselmanWallach a).toSmoothModerate
    (P.full_casselmanWallach b) _ (P.fullMap_equivariant f hf)

theorem source_open (h : Function.Surjective f) : IsOpenMap f := by
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  let : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup
  have := a.complete
  have := a.poly
  have := a.count
  have := b.complete
  have := b.poly
  have := b.count
  have := b.separated
  have := OpenCell.frechet_baire F
  exact OpenCell.open_of_surjective f h

theorem fullMap_surjective (h : Function.Surjective f) :
    IsOpenMap (P.fullMap f hf) ∧ Function.Surjective (P.fullMap f hf) := by
  have := a.poly
  have := a.count
  have := b.poly
  exact P.fullMap_open f hf h (P.source_open f a b h)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
