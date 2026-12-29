import CombUnipotent.Howe.CompactJetFinite

/-!
# Projecting all weak derivatives at once

On a finite-dimensional invariant subspace the orthogonal projection
of a weak jet is exactly the jet of the projected constant term.
The proof tests only against vectors of that subspace.
-/

noncomputable section
namespace BMSZ.Howe.CompactJet
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Analysis.StarExact.Decay Theory.GoodSobolev Filter Topology
open scoped Classical InnerProductSpace ComplexConjugate

variable {E H ι : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (j : E →L[ℂ] H) (D : ι → E →L[ℂ] E)

def Preserves (W : Submodule ℂ E) : Prop := ∀ i x, x ∈ W → D i x ∈ W

variable (W : Submodule ℂ E) [FiniteDimensional ℂ W]

abbrev projection : H →L[ℂ] H := (W.map j.toLinearMap).starProjection

theorem projection_inner (y : H) {x : E} (hx : x ∈ W) :
    ⟪j x,y⟫_ℂ = ⟪j x,projection j W y⟫_ℂ := by
  apply sub_eq_zero.mp
  rw [← inner_sub_right]
  let V := W.map j.toLinearMap
  exact (V.mem_orthogonal _).mp (Submodule.sub_starProjection_mem_orthogonal y)
    _ ⟨x,hx,rfl⟩

variable (hs : Skew j D) (hw : Preserves D W)
  {u : List ι → H} (hu : u ∈ domain j D)

include hs hw hu in
theorem projection_step (i : ι) (w : List ι) {x : E} (hx : x ∈ W)
    (e : projection j W (u w) = j x) : projection j W (u (i :: w)) = j (D i x) := by
  let V := W.map j.toLinearMap
  refine Submodule.eq_starProjection_of_mem_orthogonal (K := V)
    ⟨D i x,hw i x hx,rfl⟩ ((V.mem_orthogonal _).mpr ?_)
  rintro _ ⟨y,hy,rfl⟩
  change ⟪j y,u (i :: w) - j (D i x)⟫_ℂ = 0
  rw [inner_sub_right,hu i w y,hs i y x,projection_inner j W _ (hw i y hy),e,sub_self]

include hs hw hu in
theorem projection_jet :
    ∃ x ∈ W, ∀ w, projection j W (u w) = jet j D x w := by
  obtain ⟨x,hx,e⟩ := (W.map j.toLinearMap).starProjection_apply_mem (u [])
  refine ⟨x,hx,fun w ↦ ?_⟩
  suffices op D w x ∈ W ∧ projection j W (u w) = j (op D w x) from this.2
  induction w with
  | nil => exact ⟨hx,e.symm⟩
  | cons i w ih =>
    exact ⟨hw i _ ih.1,projection_step j D W hs hw hu i w ih.1 ih.2⟩

end BMSZ.Howe.CompactJet
