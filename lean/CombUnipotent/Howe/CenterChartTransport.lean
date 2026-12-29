import CombUnipotent.Howe.CenterAlgebraChange
import CombUnipotent.Howe.CenterAtStage

/-!
# Comparison of single-group charts on the real enveloping algebras

Go to the complex matrices, change the adapted basis and return
through the second real chart. This keeps the entire tangent and
the invariant subalgebra under the full isometry group.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.RootDensity
open GoodOscillator BMSZ.Howe.JointTest BMSZ.AC JAMS
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {S A : ClassicalGroup} {B C : Type} [Ring B] [Ring C] [Algebra ℂ B] [Algebra ℂ C]
  {D : Directions S.G B} {E : Directions A.G C}
  (v : Realization S D) (w : Realization A E)
  {m : ℕ} {f : Family} (b : Adaptation S.space m f) (c : Adaptation A.space m f)

def changeChart : B ≃ₐ[ℂ] C :=
  ((complexChart v).trans (b.algebraChange c)).trans (complexChart w).symm

theorem changeChart_symm : (changeChart v w b c).symm = changeChart w v c b := rfl

theorem changeChart_skew (X : matrixLie S.space) :
    changeChart v w b c (skewElement v X) = skewElement w (b.lieChange c X) := by
  change (complexChart w).symm (b.algebraChange c (complexChart v (skewElement v X))) = _
  rw [chart_skew,Adaptation.algebraChange_gen]
  rfl

theorem changeChart_tangent (x : B) :
    x ∈ v.tangent → changeChart v w b c x ∈ w.tangent := by
  rw [tangent_eq_range,tangent_eq_range]
  rintro ⟨X,rfl⟩
  exact ⟨_,(changeChart_skew v w b c X).symm⟩

theorem changeChart_back (x : C) :
    x ∈ w.tangent ↔ (changeChart v w b c).symm x ∈ v.tangent := by
  refine ⟨changeChart_tangent w v c b x,fun h ↦ ?_⟩
  simpa only [AlgEquiv.apply_symm_apply] using
    changeChart_tangent v w b c _ h

theorem changeChart_invariants (x : B) :
    changeChart v w b c x ∈ realInvariants w ↔ x ∈ realInvariants v := by
  rw [realInvariants_mem,realInvariants_mem]
  change (∀ g, AC.Isometry.twist g
    (complexChart w ((complexChart w).symm (b.algebraChange c (complexChart v x)))) =
    complexChart w ((complexChart w).symm (b.algebraChange c (complexChart v x)))) ↔ _
  simp only [AlgEquiv.apply_symm_apply]
  exact b.algebraChange_fixed c _

variable {Z : Type} {s : Signature} (z : Center s Z B)

def changeIndex (e : B ≃ₐ[ℂ] C) : Center s Z C where
  incl := e ∘ z.incl
  value := z.value
  separates i j h := congrArg e (z.separates i j h)

theorem changeChart_range (h : Set.range z.incl = (realInvariants v : Set B)) :
    Set.range (changeIndex z (changeChart v w b c)).incl = (realInvariants w : Set C) := by
  ext y
  obtain ⟨x,rfl⟩ := (changeChart v w b c).surjective y
  change (∃ i, changeChart v w b c (z.incl i) = changeChart v w b c x) ↔
    changeChart v w b c x ∈ realInvariants w
  rw [changeChart_invariants]
  change _ ↔ x ∈ (realInvariants v : Set B)
  rw [← h]
  exact exists_congr fun _ ↦ (changeChart v w b c).injective.eq_iff

end BMSZ.Theory.Paper.Howe
