import CombUnipotent.Howe.Chains
import CombUnipotent.Analysis.NativeClosure
import CombUnipotent.Howe.Joint

/-!
# The simple head and the positive quotient of JAMS Theorem 10.9

Uniqueness on the full lift follows from the joint statement alone.
The native closure theorem supplies the length of the full lift.
It also gives finite length on each Hausdorff open joint image.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

open Symplectic

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {π : A.G →* (E →L[ℂ] E)}
  (a : CasselmanWallach P.source π) [Nontrivial E]
  (s : Positive.Irreducible (fun g ↦ (π g).toLinearMap))

theorem head_of_joint (j : JointHowe P.ω π) (m : CasselmanWallach P.target (full P.ω π))
    [hn : Nontrivial (LiftSpace P.ω π)] :
    ∃! M : Invariant (full P.ω π), MaximalIn (whole (full P.ω π)) M := by
  have : Nontrivial (CompletedTensor E (Model P.dim) ⧸ Positive.Target.rel π (Symplectic.source P.ω)) := hn
  exact m.simple_head (full_howe j)

include a s in
theorem CompactLayers.head (D : P.CompactLayers)
    [Nontrivial (LiftSpace P.ω π)] :
    ∃! M : Invariant (full P.ω π), MaximalIn (whole (full P.ω π)) M :=
  head_of_joint (D.joint a s) (P.full_casselmanWallach a)

include a s in
theorem head_zero (hz : S.sig.dim = 0 ∨ A.sig.dim = 0) [Nontrivial (LiftSpace P.ω π)] :
    ∃! M : Invariant (full P.ω π), MaximalIn (whole (full P.ω π)) M :=
  head_of_joint (joint_zero (P := P) hz a s) (P.full_casselmanWallach a)

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {σ : S.G →* (Y →L[ℂ] Y)} {q : CompletedTensor E (Model P.dim) →L[ℂ] Y}
  {B : Positive.Form Y}

omit [Nontrivial E] in
include a in
/-- Every open joint image in the given topology belongs to the target category. -/
theorem JointMap.category (j : P.JointMap π σ q) : CasselmanWallach P.target σ := by
  have := j.separated
  obtain ⟨p, ho, hs, _, he⟩ := j.factors
  have h := j.smooth a
  have := h.count
  exact (P.full_casselmanWallach a).descend p ho hs he h.complete

omit [Nontrivial E] in
/-- The target can be given by any open joint quotient. -/
theorem positive_of_joint (h : JointHowe P.ω π) (j : P.JointMap π σ q)
    (m : CasselmanWallach P.target σ) (b : Positive.UnitaryForm (fun g ↦ σ g) B) :
    Positive.Irreducible (fun g ↦ (σ g).toLinearMap) :=
  m.positive_simple (h.howe j.openMap j.onto j.equivariant j.invariant) b

include a s in
theorem CompactLayers.positive (D : P.CompactLayers) (j : P.JointMap π σ q)
    (b : Positive.UnitaryForm (fun g ↦ σ g) B) :
    Positive.Irreducible (fun g ↦ (σ g).toLinearMap) :=
  positive_of_joint (D.joint a s) j (j.category a) b

include a s in
theorem positive_zero (hz : S.sig.dim = 0 ∨ A.sig.dim = 0) (j : P.JointMap π σ q)
    (b : Positive.UnitaryForm (fun g ↦ σ g) B) :
    Positive.Irreducible (fun g ↦ (σ g).toLinearMap) :=
  positive_of_joint (joint_zero (P := P) hz a s) j (j.category a) b

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
