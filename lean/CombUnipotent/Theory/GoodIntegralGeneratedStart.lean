import CombUnipotent.Theory.GoodIntegralResidualFinite
import CombUnipotent.Analysis.IntegralTenGradedSub
import CombUnipotent.Analysis.IntegralGoodGeneration

/-! # Compact finite generators from a good filtration -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Generation
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Module MeasureTheory QuotientDual
open scoped Classical

variable {V X : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  {K D I : Type*} [Group K] [Group D] [Fintype I]
  [TopologicalSpace X] {i : K →* D} {t : D → X →L[ℂ] X}
  {P : Paths V D I} {F : Layers V X}

def Stable (A : Coordinate V → Module.End ℂ X) (S : Submodule ℂ X) : Prop :=
  ∀ a x, x ∈ S → A a x ∈ S

/-- A single finite step generates all compact finite vectors under
the infinitesimal operators in the noncompact directions. -/
theorem start (h : Layers.Good P i t F) :
    ∃ N, ∀ S : Submodule ℂ X, Stable F.act S → F.space N ≤ S →
      ∀ x, FiniteOrbit i t x → x ∈ S := by
  have := h.good
  obtain ⟨s,hf,hs⟩ := Submodule.fg_def.mp
    (Module.Finite.fg_top (R := Poly V) (M := F.Gr))
  have hb (x : F.Gr) : ∃ r, x ∈ firstTerms F (F.space r) := by
    obtain ⟨z,rfl⟩ := F.lower.mkQ_surjective x
    obtain ⟨n,hn⟩ := z.prop.2
    refine ⟨n,z,?_,rfl⟩
    intro m
    rcases le_total n m with a|a
    · rw [hn m a]
      exact (F.space n).zero_mem
    exact F.mono a (z.prop.1 m)
  choose r hr using hb
  obtain ⟨N,hN⟩ := (hf.image r).bddAbove
  refine ⟨N,fun S hu hn x hx ↦ ?_⟩
  let Q : Submodule (Poly V) F.Gr :=
    { toAddSubmonoid := (firstTerms F S).toAddSubmonoid
      smul_mem' := fun p z hz ↦ polynomial_stable hu p z hz }
  have hQ : ⊤ ≤ Q := by
    rw [← hs]
    exact Submodule.span_le.mpr (fun y hy ↦ firstTerms_le
      ((F.mono (hN (Set.mem_image_of_mem r hy))).trans hn) (hr y))
  obtain ⟨n,hn'⟩ := h.exhaustive x hx
  exact recover (le_top : S ≤ ⊤) (fun _ _ ↦ hQ trivial) n hn' (Submodule.mem_top)

end BMSZ.Theory.GoodIntegral.Generation
