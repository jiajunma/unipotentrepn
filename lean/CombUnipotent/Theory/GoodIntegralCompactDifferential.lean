import CombUnipotent.Theory.GoodIntegralEvaluation
import CombUnipotent.Theory.GoodIntegralSectionFamily

/-! # Pointwise compact derivatives suffice for the normalized inducing character -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace Directional

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity

attribute [local instance] ClassicalGroup.dk_compact

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections R}

/-- Continuity of each real orbit and existence of the pointwise
compact derivative as a smooth section. -/
structure CompactTest (S : ScalarSection u ψ L) : Prop where
  lines : ∀ d : ℝ → R.G, Direction d → ∀ x, Continuous (fun t ↦ L.τ (d t) x)
  pointwise : ∀ d : ℝ → R.G, Direction d → ∀ x, ∃ y, ∀ k,
    HasDerivAt (fun t ↦ S.compact (L.τ (d t) x) k) (S.compact y k) 0

def atGroup (S : ScalarSection u ψ L) (g : R.G) : L.X →L[ℂ] ℂ :=
  (ContinuousMap.evalCLM ℂ (1 : R.native.K)).comp (S.compact.comp (L.τ g))

theorem atGroup_apply (S : ScalarSection u ψ L) (g : R.G) (x : L.X) :
    atGroup S g x = S.compact (L.τ g x) 1 := rfl

theorem CompactTest.evaluation {S : ScalarSection u ψ L} (h : CompactTest S) :
    Evaluation (atGroup S) L.τ where
  separates x y e := by
    apply S.inj
    ext k
    simpa only [atGroup_apply,S.translate] using e (R.native.K.subtype k)
  moves i g := ⟨i*g,fun x ↦ by rw [atGroup_apply,atGroup_apply,map_mul]; rfl⟩
  lines := h.lines
  pointwise d hd x := by
    obtain ⟨y,hy⟩ := h.pointwise d hd x
    refine ⟨y,fun g ↦ ?_⟩
    obtain ⟨p,k,rfl⟩ := u.frame.native.decompose g
    simp only [atGroup_apply,S.formula]
    exact (hy k).const_mul _

theorem CompactTest.first {S : ScalarSection u ψ L} (h : CompactTest S) :
    InfinitesimalAction L.τ := h.evaluation.first

end Directional

end BMSZ.Theory.GoodIntegral
