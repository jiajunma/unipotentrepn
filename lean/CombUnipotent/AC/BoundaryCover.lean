import CombUnipotent.AC.FiniteCharts

/-! # A finite polynomial cover of a classical stratum disjoint from a boundary subset -/

noncomputable section
namespace BMSZ.AC.Boundary
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open scoped Classical

open Analysis.SectionTen.Moment Orbit Orbit.Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle
open ClassicalSpace.PolarOrbit.Graded ClassicalSpace.PolarOrbit.Infinitesimal
open BMSZ.Moment (Mode)
open DualSpace

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}


variable [FiniteDimensional ℂ V]

/-- All rank constraints are enforced at once on each principal open. -/
theorem certificate {ys : DualPart} {T : Set (Module.End ℂ V)}
    (hc : T ⊆ shapeClosure Q ys) (hd : Disjoint T (shape Q ys)) (x : shape Q ys) :
    ∃ p : Zariski.functions (Module.End ℂ V), p.val x.val ≠ 0 ∧ ∀ y ∈ T, p.val y = 0 := by
  obtain ⟨p,hp,hx,hl⟩ := Zariski.certificate (S := x.val) x.prop.2.nilpotent (fun _ ↦ le_rfl)
  refine ⟨⟨p,hp⟩,by change p x.val ≠ 0; rw [hx]; exact one_ne_zero,fun y hy ↦ ?_⟩
  have hg := closure_rank Q ys (hc hy)
  by_contra h
  exact (Set.disjoint_left.mp hd hy)
    ⟨hg.1,fun n ↦ le_antisymm (hg.2 n) ((x.prop.2 n).symm.le.trans (hl y h n))⟩

/-- Finiteness follows from the Noetherian ring of polynomial functions
on the ambient matrices, independently of the components of the orbit. -/
theorem boundary_cover {ys : DualPart} {T : Set (Module.End ℂ V)}
    (hc : T ⊆ shapeClosure Q ys) (hd : Disjoint T (shape Q ys)) :
    ∃ s : Set (shape Q ys), s.Finite ∧
      ∃ p : s → Zariski.functions (Module.End ℂ V),
      (∀ i, ∀ y ∈ T, (p i).val y = 0) ∧ ∀ x ∈ shape Q ys, ∃ i, (p i).val x ≠ 0 := by
  choose f hn hz using certificate hc hd
  obtain ⟨s,hs,he⟩ := finite_opens f
  refine ⟨s,hs,fun i ↦ f i.val,fun i ↦ hz _,fun x hx ↦ ?_⟩
  obtain ⟨i,hi,hf⟩ := he _ _ (hn ⟨x,hx⟩)
  exact ⟨⟨i,hi⟩,hf⟩

end BMSZ.AC.Boundary
