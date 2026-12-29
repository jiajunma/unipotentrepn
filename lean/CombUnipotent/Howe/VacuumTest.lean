import CombUnipotent.Howe.VacuumOpen

/-!
# Detection by a fixed source vector in a joint quotient

A nonzero open quotient cannot kill the tensor of any nonzero
source vector in the inverse compact type with the vacuum.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Theory.GoodCoinvariant Theory.InducedUnitary Theory.WavefrontRow.Incidence
open QuotientDual Symplectic Heisenberg BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.Moment.Layers (image_topology)

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}
  {E Y : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {π : A.G →* (E →L[ℂ] E)} {σ : S.G →* (Y →L[ℂ] Y)}
  {q : CompletedTensor E (Model P.dim) →L[ℂ] Y}

theorem JointMap.vacuum_nonzero (j : P.JointMap π σ q)
    (a : CasselmanWallach P.source π) (s : Positive.Irreducible (fun g ↦ (π g).toLinearMap))
    {x : E} (hx : x ≠ 0) (hk : ∀ k : A.native.K, π k.val⁻¹ x = P.sourceCharacter k • x) :
    q (pureTensor x (Vacuum.vector P.dim)) ≠ 0 := by
  have := a.poly
  have := a.separated
  have := j.separated
  have := image_topology q j.openMap j.onto
  have := (j.smooth a).poly
  have sx : (Germs.action π).Simple := ⟨nontrivial_of_ne x 0 hx,s⟩
  let b := JointMap.openJoint j
  have hn : b.restrict.Nonzero := by
    by_contra e
    exact j.nonzero (CompletedTensor.ext _ _ fun u w ↦
      Classical.byContradiction fun h ↦ e ⟨u,w,h⟩)
  exact vacuum_test (P := P) (X := Germs.action π) (Y := Germs.action σ)
    sx b.restrict hn hx hk

theorem full_vacuum (a : CasselmanWallach P.source π)
    (s : Positive.Irreducible (fun g ↦ (π g).toLinearMap))
    {x : E} (hx : x ≠ 0) (hk : ∀ k : A.native.K, π k.val⁻¹ x = P.sourceCharacter k • x) :
    Nontrivial (LiftSpace P.ω π) ↔
      (differences P.ω π).mkQ (pureTensor x (Vacuum.vector P.dim)) ≠ 0 := by
  let M := differences P.ω π
  constructor
  · intro h
    have ht : Nontrivial (CompletedTensor E (Model P.dim) ⧸ M) := h
    have j : P.JointMap π (full P.ω π) M.mkQL := by
      refine ⟨(P.full_casselmanWallach a).separated,M.mkQ_surjective,M.isOpenMap_mkQ,
        ?_,fun _ _ ↦ rfl,?_⟩
      · obtain ⟨z,hz⟩ := exists_ne (0 : CompletedTensor E (Model P.dim) ⧸ M)
        obtain ⟨w,rfl⟩ := M.mkQ_surjective z
        exact fun e ↦ hz (DFunLike.congr_fun e w)
      intro g z
      exact (Submodule.Quotient.eq M).mpr
        (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g,z,rfl⟩))
    exact j.vacuum_nonzero a s hx hk
  intro h
  exact nontrivial_of_ne _ _ h

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
