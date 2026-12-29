import CombUnipotent.Analysis.NativeTheta
import CombUnipotent.Analysis.OpenCellQuotient

/-!
# Independence of the presentation of the full theta quotient

The closed relations are carried in both directions, so the comparison
is a homeomorphism. An open surjective intertwiner suffices to transfer
the chain conditions once the target topology is identified.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

open Theory Theory.InducedUnitary Symplectic

variable {S A : ClassicalGroup} {E Y : Type} [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]

theorem CasselmanWallach.transport [T2Space Y] {d : A.CoverData}
    {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (Y →L[ℂ] Y)}
    (a : CasselmanWallach d π) (e : E ≃L[ℂ] Y) (he : ∀ g x, e (π g x) = σ g (e x)) :
    CasselmanWallach d σ := by
  have := a.count
  have := e.symm.toHomeomorph.isInducing.firstCountableTopology
  apply a.descend e.toContinuousLinearMap e.isOpenMap e.surjective he
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  let : UniformSpace Y := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup Y := isUniformAddGroup_of_addCommGroup
  let j : E ≃ᵤ Y := ⟨e.toLinearEquiv.toEquiv, e.toContinuousLinearMap.uniformContinuous,
    e.symm.toContinuousLinearMap.uniformContinuous⟩
  exact j.completeSpace_iff.mp a.complete

theorem equiv_relations [ContinuousConstSMul ℂ E] [ContinuousConstSMul ℂ Y]
    {G : Type} (a : G → E →L[ℂ] E) (b : G → Y →L[ℂ] Y)
    (e : E ≃L[ℂ] Y) (he : ∀ g x, e (a g x) = b g (e x)) :
    relations a = (relations b).comap e.toLinearEquiv.toLinearMap := by
  refine le_antisymm (StarExact.map_relations e.toContinuousLinearMap he) ?_
  have hi (g y) : e.symm (b g y) = a g (e.symm y) := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  intro x hx
  have h : e.symm (e x) ∈ relations a :=
    StarExact.map_relations (a := b) (b := a) e.symm.toContinuousLinearMap hi hx
  rwa [e.symm_apply_apply] at h

namespace SchrödingerPair

variable (P : SchrödingerPair S A) (X : Theory.Action A.G)
  (F : Theory.Action (S.G × A.G))
  (i : CompletedTensor X.V (Model P.dim) ≃L[ℂ] F.V)
  (hi : ∀ g h x w, i (pureTensor (X.act h x) ((P.ω.atPoint (g,h)).op w)) =
    F.act (g,h) (i (pureTensor x w)))

include hi

theorem tensor_presentation (g : S.G) (h : A.G) (z : CompletedTensor X.V (Model P.dim)) :
    i (CompletedTensor.map (operators X h) (P.ω.atPoint (g,h)).op.toContinuousLinearMap z) =
      F.act (g,h) (i z) := by
  have he : i.toContinuousLinearMap.comp
        (CompletedTensor.map (operators X h) (P.ω.atPoint (g,h)).op.toContinuousLinearMap) =
      (operators F (g,h)).comp i.toContinuousLinearMap := by
    apply CompletedTensor.ext
    intro x w
    rw [ContinuousLinearMap.comp_apply, CompletedTensor.map_pure]
    exact hi g h x w
  exact DFunLike.congr_fun he z

/-- The equivalence is given by the specified tensor isomorphism followed
by the specified quotient projection. -/
theorem full_presentation (Z : Theory.Action S.G) (hz : F.Coinvariants Z) :
    ∃ e : (CompletedTensor X.V (Model P.dim) ⧸ differences P.ω (operators X)) ≃L[ℂ] Z.V,
      ∀ g x, e (full P.ω (operators X) g x) = Z.act g (e x) := by
  obtain ⟨q, hq, ho, hk, hg⟩ := hz
  let N := differences P.ω (operators X)
  have hn : N = (q.comp i.toContinuousLinearMap).toLinearMap.ker := by
    have he := equiv_relations (fun h ↦ CompletedTensor.map (operators X h) (Symplectic.source P.ω h))
      (GoodCoinvariant.right F) i (fun h ↦ P.tensor_presentation X F i hi 1 h)
    rw [GoodCoinvariant.relations, ← hk] at he
    exact he
  obtain ⟨e,he⟩ := OpenCell.quotient_exact hn (hq.comp i.surjective) (ho.comp i.isOpenMap)
  refine ⟨e, fun g x ↦ ?_⟩
  obtain ⟨z,rfl⟩ := N.mkQ_surjective x
  have ht := P.tensor_presentation X F i hi g 1 z
  rw [map_one] at ht
  change e (N.mkQ (CompletedTensor.map (1 : X.V →L[ℂ] X.V)
    (P.ω.atPoint (g,1)).op.toContinuousLinearMap z)) = _
  rw [he, he, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact (congrArg q ht).trans (hg g _)

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
