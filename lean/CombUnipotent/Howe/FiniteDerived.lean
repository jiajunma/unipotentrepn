import CombUnipotent.Howe.FiniteVelocity

/-!
# Harish-Chandra action of a smooth moderate representation

Every real compact lift and every native derivative are retained.
The two chain conditions enter later, when the original representation
is Casselman–Wallach.
-/

noncomputable section
namespace BMSZ.AC
open Module Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.SectionTen.Moment Cycle.Stabilizer.SquareRoot PolynomialImage
open Theory.GoodIntegral.Generation

variable {S : ClassicalGroup} {E : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {π : S.G →* (E →L[ℂ] E)} {n : ℤ}

theorem finite_derived (d : S.CoverData)
    (hs : ClassicalCover (cover S.space S.sig.kind n))
    (c : RealMatrix (cover S.space S.sig.kind n) (ClassicalLift.compactLift d.standard.line))
    (h : SmoothModerate S π) :
    ∃ N : HC (cover S.space S.sig.kind n) (FinitePart S π),
      RealizesFinite d π N (FinitePart S π).subtype := by
  have := h.poly
  have := h.separated
  have := separating (X := E)
  obtain ⟨r,⟨hr,hk⟩,_⟩ := finite_compact_extension d hs c h
  let N : HC (cover S.space S.sig.kind n) (FinitePart S π) := {
    K := r
    D := finiteAction d h.weakAction h
    lie := finiteAction_bracket d h.weakAction h
    cov := finiteAction_cov d h.weakAction h hs.sheets hr hk
    reg := hr
    diff := by
      intro a
      obtain ⟨p,hp,hv⟩ := compact_curve hs a
      exact ⟨p,hp.origin,hv,curve_entry hp,
        finiteAction_compact d h.weakAction h hs c hr hk a p hp hv⟩ }
  refine ⟨N,Subtype.val_injective,Submodule.range_subtype _,?_,derivative d h.weakAction,
    finiteAction_direction d h.weakAction h⟩
  intro k x
  change (r _ x).val = _
  rw [hk,finiteCompact_apply]
  rfl

end BMSZ.AC
