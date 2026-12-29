import CombUnipotent.Howe.VacuumOpenEquiv
import CombUnipotent.Howe.Consequences

/-!
# The kernel of a joint quotient inside the full smooth lift

Every nonzero open simple quotient detects the same largest proper
closed subrepresentation of the full lift. The kernel is tested on
representatives of the original completed tensor.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Symplectic Heisenberg QuotientDual

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}
  {E Y : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {π : A.G →* (E →L[ℂ] E)} {σ : S.G →* (Y →L[ℂ] Y)}
  {q : CompletedTensor E (Model P.dim) →L[ℂ] Y}

theorem JointMap.full_nonzero (j : P.JointMap π σ q) : Nontrivial (LiftSpace P.ω π) := by
  obtain ⟨f,_,_,hf,_⟩ := j.factors
  by_contra h
  have := not_nontrivial_iff_subsingleton.mp h
  apply j.nonzero
  ext z
  rw [← hf,Subsingleton.elim ((differences P.ω π).mkQ z) 0,map_zero]
  rfl

theorem JointMap.full_head (j : P.JointMap π σ q)
    (a : CasselmanWallach P.source π) [Nontrivial E]
    (s : Positive.Irreducible (fun g ↦ (π g).toLinearMap))
    (t : Positive.Irreducible (fun g ↦ (σ g).toLinearMap)) :
    ∃ M : Invariant (full P.ω π), MaximalIn (whole (full P.ω π)) M ∧
      (∀ N : Invariant (full P.ω π), N < whole (full P.ω π) → N ≤ M) ∧
      ∀ z, (differences P.ω π).mkQ z ∈ M.val ↔ q z = 0 := by
  have := j.full_nonzero
  obtain ⟨M,hm,hu⟩ := P.simple_head a s
  refine ⟨M,hm,?_,?_⟩
  · intro N hn
    obtain ⟨R,hR,hr⟩ := maximal_in (P.full_casselmanWallach a).chains.1 hn
    exact (hu R hr) ▸ hR
  have f := full_joint (P := P) a
  have k := joint_maximal f.openMap f.onto f.equivariant f.invariant hm
  have H := P.joint_howe a s
  have hs := InductionStep.simple _ _ hm
  intro z
  exact (mapTo_zero (q := (differences P.ω π).mkQL) M z).symm.trans
    ⟨fun h ↦ H.kernel_le hs t k j h,fun h ↦ H.kernel_le t hs j k h⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
