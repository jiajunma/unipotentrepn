import CombUnipotent.Howe.ProjectsFinite

/-!
# Recovering a realization from a projection of a line

At a zero-dimensional linear group the compact-finite part of a
nonzero row is nonzero. A module of dimension at most one projecting
onto that part already realizes the compact-finite vectors.
-/

noncomputable section
namespace BMSZ.AC
open Module Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.SectionTen.Moment Analysis.Symplectic Analysis.QuotientDual
open Cycle.Stabilizer.SquareRoot

variable {S : ClassicalGroup} {E X Y : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {m : ℤ} {d : S.CoverData} {π : S.G →* (E →L[ℂ] E)}
  {M : HC (cover S.space S.sig.kind m) X} {N : HC (cover S.space S.sig.kind m) Y}

theorem RealizesFinite.pullback {i : Y →ₗ[ℂ] E} (hi : RealizesFinite d π N i)
    (q : HC.Projection M N) (hq : Function.Injective q.p) :
    RealizesFinite d π M (i.comp q.p) := by
  obtain ⟨D,hD⟩ := hi.derivative
  refine ⟨hi.injective.comp hq,?_,?_,D,?_⟩
  · rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr q.onto,Submodule.map_top,hi.image]
  · intro k x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,q.respects.compact,hi.compact]
  · intro u x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,q.respects.lie,hD]

theorem HC.ProjectsFinite.line [Finite S.G] [Nontrivial E] [FiniteDimensional ℂ X]
    {j : X →ₗ[ℂ] E} (h : HC.ProjectsFinite d π M j) (hd : finrank ℂ X ≤ 1) :
    RealizesFinite d π M j := by
  obtain ⟨T,ht,q,hq⟩ := h
  have : Nontrivial (FinitePart S π) := by
    obtain ⟨x,hx⟩ := exists_ne (0 : E)
    have he : x ∈ FinitePart S π := Module.Finite.span_of_finite ℂ
      (Set.finite_range (fun k : S.native.K ↦ π k.val x))
    exact ⟨⟨⟨x,he⟩,0,fun e ↦ hx (congrArg Subtype.val e)⟩⟩
  have := FiniteDimensional.of_surjective q.p q.onto
  have e : finrank ℂ X = finrank ℂ (FinitePart S π) := le_antisymm
    (hd.trans (finrank_pos (R := ℂ))) (LinearMap.finrank_le_finrank_of_surjective q.onto)
  have hi := ht.pullback q ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mpr q.onto)
  rwa [show (FinitePart S π).subtype.comp q.p = j from LinearMap.ext hq] at hi

end BMSZ.AC
