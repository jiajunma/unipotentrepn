import CombUnipotent.Analysis.IntegralCompareRestriction

/-! # An intrinsic association on representations from graded data -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Layers
open Module
open scoped Classical

open MeasureTheory QuotientDual StarExact
universe u
variable {X Y : Type u} {V H K D B : Type*} [Group H] [Group K] [TopologicalSpace K]
  [MeasurableSpace K] [Fintype D] [AddCommGroup V] [Module ℂ V] [AddCommGroup B] [PartialOrder B]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [AddCommGroup Y] [Module ℂ Y]
  [TopologicalSpace Y] {i : K →* H} {P : Paths V H D} {t : H →* (X →L[ℂ] X)}
  {r : H →* (Y →L[ℂ] Y)} {dk : Measure K}

/-- A partial invariant of representations, calculated using any valid good filtration. -/
def Computes (P : Paths V H D) (dk : Measure K) (i : K →* H)
    (C : Associated.{u} (Poly V) K B) (t : H →* (X →L[ℂ] X)) (v : B) : Prop :=
  Admits dk i t ∧ ∃ (F : Layers V X) (hF : Good P i t F),
    C.valid hF.compact ∧ C.value hF.compact = v

variable {C : Associated.{u} (Poly V) K B} {v w : B}

theorem Computes.read (h : Computes P dk i C t v)
    {F : Layers V X} (hF : Good P i t F) (hv : C.valid hF.compact) :
    C.value hF.compact = v := by
  have := h.1.dual
  obtain ⟨G,hG,hg,rfl⟩ := h.2
  exact Good.independent C hF hG hv hg

theorem Computes.unique (h : Computes P dk i C t v) (g : Computes P dk i C t w) :
    v = w := by
  obtain ⟨F,hF,hf,rfl⟩ := h.2
  exact g.read hF hf

theorem Computes.positive (h : Computes P dk i C t v) : 0 ≤ v := by
  obtain ⟨F,hF,hf,rfl⟩ := h.2
  exact C.positive hf

theorem Computes.zero [Subsingleton X] (h : Computes P dk i C t v) : v = 0 := by
  obtain ⟨F,hF,hf,rfl⟩ := h.2
  have : Subsingleton F.Gr := by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨x,rfl⟩ := F.lower.mkQ_surjective x
    obtain ⟨y,rfl⟩ := F.lower.mkQ_surjective y
    exact congrArg _ (Subsingleton.elim _ _)
  exact (C.zero hF.compact).2

end BMSZ.Analysis.SectionTen.Moment.Layers
