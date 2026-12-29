import CombUnipotent.Howe.FiniteSubmodules
import CombUnipotent.Howe.FiniteDerived

/-!
# Uniqueness in the actual compact-finite coordinates

The real compact restriction fixes the rational action. Equality of
the infinitesimal compact operators follows by testing along the same
curve. Noncompact directions are read directly on the given action.
-/

noncomputable section
namespace BMSZ.AC
open Module Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.SectionTen.Moment Cycle.Stabilizer.SquareRoot PolynomialImage
open Theory.GoodIntegral.Generation

variable {S : ClassicalGroup} {E X : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup X] [Module ℂ X]
  {π : S.G →* (E →L[ℂ] E)} {n : ℤ} {d : S.CoverData}
  {M N : HC (cover S.space S.sig.kind n) X} {j : X →ₗ[ℂ] E}

theorem RealizesFinite.unique [SeparatingDual ℂ E]
    (hs : ClassicalCover (cover S.space S.sig.kind n)) (hM : RealizesFinite d π M j)
    (hN : RealizesFinite d π N j) : M = N := by
  have hk : M.K = N.K := by
    apply rational_unique hs.sheets (lift_onto d n) M.reg N.reg
    intro k
    exact LinearMap.ext fun x ↦ hM.injective ((hM.compact k x).trans (hN.compact k x).symm)
  have hd : M.D = N.D := by
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro x
    obtain ⟨b,u,rfl⟩ := HC.split_directions a
    rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply]
    congr 1
    · apply sub_eq_zero.mp
      apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
      intro l
      obtain ⟨p,hp,hv,hu,_⟩ := M.diff b
      have h := M.velocity_along hs b p hp hv hu x l
      rw [hk] at h
      rw [map_sub,sub_eq_zero]
      exact h.unique (N.velocity_along hs b p hp hv hu x l)
    obtain ⟨D,_⟩ := hM.derivative
    exact hM.injective ((hM.direction D u x).trans (hN.direction D u x).symm)
  cases M
  cases N
  cases hk
  cases hd
  rfl

theorem finite_coordinates (d : S.CoverData)
    (hs : ClassicalCover (cover S.space S.sig.kind n))
    (c : RealMatrix (cover S.space S.sig.kind n) (ClassicalLift.compactLift d.standard.line))
    (h : CasselmanWallach d π) :
    ∃! M : HC (cover S.space S.sig.kind n) (FinitePart S π),
      RealizesFinite d π M (FinitePart S π).subtype ∧ M.FiniteLength := by
  have := h.poly
  have := h.separated
  have := separating (X := E)
  obtain ⟨T,ht⟩ := finite_derived d hs c h.toSmoothModerate
  exact ⟨T,⟨ht,ht.length h⟩,fun _ ha ↦ ha.1.unique hs ht⟩

end BMSZ.AC
