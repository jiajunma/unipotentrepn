import CombUnipotent.Howe.Chains
import CombUnipotent.Howe.Finite
import CombUnipotent.Howe.Joint

/-!
# The simple head and the positive quotient of JAMS Theorem 10.9

Uniqueness on the full lift follows from the joint statement alone.
Existence uses the length of the full lift and its nonvanishing. Positivity
of an open quotient only requires length on that quotient.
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
theorem CompactLayers.head (D : P.CompactLayers) (h : P.ThetaLength)
    [Nontrivial (LiftSpace P.ω π)] :
    ∃! M : Invariant (full P.ω π), MaximalIn (whole (full P.ω π)) M :=
  head_of_joint (D.joint a s) (P.full_of_closure (P.closure_iff_length.mpr h) a)

include a s in
theorem head_zero (hz : S.sig.dim = 0 ∨ A.sig.dim = 0) [Nontrivial (LiftSpace P.ω π)] :
    ∃! M : Invariant (full P.ω π), MaximalIn (whole (full P.ω π)) M :=
  head_of_joint (joint_zero (P := P) hz a s) (P.full_of_closure (P.closure_zero hz) a)

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {σ : S.G →* (Y →L[ℂ] Y)} {q : CompletedTensor E (Model P.dim) →L[ℂ] Y}
  {B : Positive.Form Y}

omit [Nontrivial E] in
/-- The target can be given by any open joint quotient. -/
theorem positive_of_joint (h : JointHowe P.ω π) (j : P.JointMap π σ q)
    (m : CasselmanWallach P.target σ) (b : Positive.UnitaryForm (fun g ↦ σ g) B) :
    Positive.Irreducible (fun g ↦ (σ g).toLinearMap) :=
  m.positive_simple (h.howe j.openMap j.onto j.equivariant j.invariant) b

include a s in
theorem CompactLayers.positive (D : P.CompactLayers) (j : P.JointMap π σ q)
    (m : CasselmanWallach P.target σ) (b : Positive.UnitaryForm (fun g ↦ σ g) B) :
    Positive.Irreducible (fun g ↦ (σ g).toLinearMap) :=
  positive_of_joint (D.joint a s) j m b

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
