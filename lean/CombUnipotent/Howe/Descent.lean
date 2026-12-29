import CombUnipotent.Analysis.NativeRallisLength
import CombUnipotent.Howe.Native
import CombUnipotent.Howe.Open
import CombUnipotent.Analysis.NativePresentation
import CombUnipotent.Analysis.NativeSmooth
import CombUnipotent.Analysis.IntegralCompareAdmits

/-!
# The actual joint quotients of §10

The target of a joint quotient is initially given only a Hausdorff topology.
The open surjection from the completed tensor supplies its topological group
structure. Descent from the full lift then gives smoothness, completeness and
moderate growth, with no assumption on the length of that lift.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

open Theory Theory.GoodCoinvariant Theory.InducedUnitary Theory.WavefrontRow.Incidence
open MeasureTheory QuotientDual Symplectic
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable polynormable_quotient first_quotient

variable {S A : ClassicalGroup} {E Y : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]

theorem SmoothModerate.image [IsTopologicalAddGroup Y] [T2Space Y]
    {π : S.G →* (E →L[ℂ] E)} {σ : S.G →* (Y →L[ℂ] Y)} (h : SmoothModerate S π)
    (q : E →L[ℂ] Y) (ho : IsOpenMap q) (hs : Function.Surjective q)
    (he : ∀ g x, q (π g x) = σ g (q x)) : SmoothModerate S σ := by
  have := h.count
  have := h.poly
  obtain ⟨_, hy⟩ := open_quotient_frechet h.complete q ho hs
  exact h.descend q ho hs he hy

namespace SchrödingerPair

variable (P : SchrödingerPair S A) {π : A.G →* (E →L[ℂ] E)}
  {σ : S.G →* (Y →L[ℂ] Y)} {f : CompletedTensor E (Model P.dim) →L[ℂ] Y}

abbrev JointMap (π : A.G →* (E →L[ℂ] E)) (σ : S.G →* (Y →L[ℂ] Y))
    (f : CompletedTensor E (Model P.dim) →L[ℂ] Y) :=
  InductionStep.Joint ((Symplectic.target P.ω).onTensor E)
    (fun h ↦ CompletedTensor.map (π h) (Symplectic.source P.ω h)) σ f

variable {P} (j : P.JointMap π σ f)

include j

/-- A joint quotient is an open equivariant quotient of the full lift. -/
theorem JointMap.factors :
    ∃ q : (CompletedTensor E (Model P.dim) ⧸ differences P.ω π) →L[ℂ] Y,
      IsOpenMap q ∧ Function.Surjective q ∧
      (∀ x, q ((differences P.ω π).mkQ x) = f x) ∧
      ∀ g x, q (full P.ω π g x) = σ g (q x) := by
  have := j.separated
  let N := differences P.ω π
  have hn : N ≤ f.toLinearMap.ker := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) f.isClosed_ker
    rintro _ ⟨h, z, rfl⟩
    exact show f (_ - z) = 0 by rw [map_sub, j.invariant, sub_self]
  let q : (CompletedTensor E (Model P.dim) ⧸ N) →L[ℂ] Y :=
    ⟨N.liftQ f.toLinearMap hn, N.isQuotientMap_mkQ.continuous_iff.mpr f.continuous⟩
  have ho : IsOpenMap q := IsOpenMap.of_comp N.continuous_mkQ N.mkQ_surjective j.openMap
  have hs : Function.Surjective q := by
    intro y
    obtain ⟨x, rfl⟩ := j.onto y
    exact ⟨N.mkQ x, rfl⟩
  refine ⟨q, ho, hs, fun _ ↦ rfl, ?_⟩
  intro g y
  obtain ⟨x, rfl⟩ := N.mkQ_surjective y
  exact j.equivariant g x

theorem JointMap.smooth [IsTopologicalAddGroup Y]
    (a : CasselmanWallach P.source π) : SmoothModerate S σ := by
  have := a.poly
  have := a.count
  have := j.separated
  obtain ⟨q, ho, hs, _, he⟩ := j.factors
  exact (P.full_smooth π).image q ho hs he

theorem JointMap.simple [IsTopologicalAddGroup Y] [ContinuousSMul ℂ Y] [T2Space Y]
    (s : Positive.Irreducible (fun g ↦ (σ g).toLinearMap)) : (Germs.action σ).Simple := by
  refine ⟨?_, s⟩
  change Nontrivial Y
  by_contra hn
  have : Subsingleton Y := not_nontrivial_iff_subsingleton.mp hn
  exact j.nonzero (ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _)

variable [ContinuousSMul ℂ E] [T2Space E] [IsTopologicalAddGroup Y]
  [ContinuousSMul ℂ Y] [T2Space Y]

def JointMap.openJoint : P.smoothPair.OpenJoint (Germs.action π) (Germs.action σ) where
  map := f
  openMap := j.openMap
  onto := j.onto
  equivariant := by
    intro g h x w
    change S.G at g
    change A.G at h
    change E at x
    change Model P.dim at w
    have e := (j.equivariant g (CompletedTensor.map (π h) (Symplectic.source P.ω h)
      (pureTensor x w))).trans (congrArg (σ g) (j.invariant h (pureTensor x w)))
    change f (CompletedTensor.map (ContinuousLinearMap.id ℂ E)
      (P.ω.atPoint (g, 1)).op.toContinuousLinearMap _) = _ at e
    rw [CompletedTensor.map_pure, CompletedTensor.map_pure] at e
    have he : (P.ω.atPoint (g, 1)).op ((P.ω.atPoint (1, h)).op w) =
        (P.ω.atPoint (g, h)).op w := by
      rw [← P.ω.mul, Prod.mk_mul_mk, mul_one, one_mul]
    change f (pureTensor (π h x) ((P.ω.atPoint (g, 1)).op ((P.ω.atPoint (1, h)).op w))) = _ at e
    rw [he] at e
    exact e

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
