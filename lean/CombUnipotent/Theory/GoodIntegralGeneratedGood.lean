import CombUnipotent.Theory.GoodIntegralGeneratedDegrees

/-! # Good filtrations from Lie relations and finite generation -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Generation
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Module MeasureTheory QuotientDual
open scoped Classical

variable {V X : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  {K D I : Type*} [Group K] [Group D] [Fintype I]
  [TopologicalSpace X] {i : K →* D} {t : D →* (X →L[ℂ] X)}
  {P : Paths V D I} {A : Coordinate V → Module.End ℂ X}

theorem good (B : Moment.Differential P t)
    (r : Relations i t B.act) (h : FiniteGeneration i t B.act) :
    ∃ F, Layers.Good P i t F := by
  obtain ⟨s,hf,hv,hgen⟩ := h
  obtain ⟨S,hs,hS,f⟩ := compact_span hf hv
  let F := filtration S B r hS f
  have hg : F.Generated 1 := by
    rintro (_|n) hn
    · omega
    exact le_rfl
  have hc := step_data S B r hS f
  refine ⟨F,hg.good (fun x ↦ by rw [map_one]; rfl)
    (fun g l x ↦ by rw [map_mul]; rfl) ⟨B,rfl⟩ (fun n ↦ (hc n).1) (fun n ↦ (hc n).2) ?_⟩
  let R := ⨆ n, F.space n
  have hr (x) : x ∈ R ↔ ∃ n, x ∈ F.space n :=
    Submodule.mem_iSup_of_directed F.space F.mono.directed_le
  have hm : Stable B.act R := by
    intro a x hx
    obtain ⟨n,hn⟩ := (hr x).mp hx
    exact (hr _).mpr ⟨n+1,F.step a n x hn⟩
  intro x hx
  refine (hr x).mp (hgen R hm (fun y hy ↦ (hr y).mpr ⟨1,hs hy⟩) ?_ x hx)
  intro y hy
  obtain ⟨n,hn⟩ := (hr y).mp hy
  exact in_finite (hc n).1 (hc n).2 hn

end BMSZ.Theory.GoodIntegral.Generation
