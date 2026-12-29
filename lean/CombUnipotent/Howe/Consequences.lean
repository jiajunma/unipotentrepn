import CombUnipotent.Howe.Harmonics
import CombUnipotent.Howe.Head
import CombUnipotent.Howe.Tower

/-!
# Real Howe duality on continuous joint maps and open quotients

All normalized pairs are allowed. The tensor uses the source itself.
Multiplicity one and the open quotient assertions use compact columns.
For uniqueness among arbitrary bilinear targets and sources we isolate
the two strictness assertions for the smooth categories.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Theory Theory.GoodCoinvariant Theory.InducedUnitary Symplectic

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)

theorem degree_spaces : Nonempty P.howePair.DegreeSpaces := by
  obtain ⟨D⟩ := P.compact_layers
  exact ⟨D.degrees⟩

theorem open_howe : P.smoothPair.OpenHowe := by
  obtain ⟨D⟩ := P.compact_layers
  exact D.smoothDegrees.openHowe

theorem howe_multiplicity {X : Action A.G} {Y : Action S.G}
    (hx : CasselmanWallach P.source (operators X)) (sx : X.Simple)
    (hy : CasselmanWallach P.target (operators Y)) (sy : Y.Simple)
    (b a : P.howePair.Joint X Y) (hb : b.Nonzero) :
    ∃ c : ℂ, ∀ x w, a.B x w = c • b.B x w := by
  obtain ⟨D⟩ := P.degree_spaces
  exact D.multiplicity hx sx hy sy b a hb

theorem howe_of_strict (s : (smoothCategory P.source).StrictProjections)
    (t : (smoothCategory P.target).StrictProjections) : P.howePair.Howe := by
  obtain ⟨D⟩ := P.degree_spaces
  exact D.howe s t

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] {π : A.G →* (E →L[ℂ] E)}
  (a : CasselmanWallach P.source π) [Nontrivial E]
  (s : Positive.Irreducible (fun g ↦ (π g).toLinearMap))

include a s

theorem joint_howe : JointHowe P.ω π := joint_of_open P.open_howe a s

theorem full_kernel : InductionStep.Howe (full P.ω π) := full_howe (P.joint_howe a s)

theorem simple_head [Nontrivial (LiftSpace P.ω π)] :
    ∃! M : Invariant (full P.ω π), MaximalIn (whole (full P.ω π)) M :=
  head_of_joint (P.joint_howe a s) (P.full_casselmanWallach a)

theorem positive_quotient {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] {σ : S.G →* (Y →L[ℂ] Y)}
    {q : CompletedTensor E (Model P.dim) →L[ℂ] Y} {B : Positive.Form Y}
    (j : P.JointMap π σ q) (b : Positive.UnitaryForm (fun g ↦ σ g) B) :
    Positive.Irreducible (fun g ↦ (σ g).toLinearMap) :=
  positive_of_joint (P.joint_howe a s) j (j.category a) b

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
