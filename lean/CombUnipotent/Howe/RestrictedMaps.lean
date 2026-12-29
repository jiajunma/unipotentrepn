import CombUnipotent.Howe.RestrictedSimple

/-!
# Isomorphism classes under compact-finite duality

Pullback of functionals reverses an isomorphism. For modules of
finite length biduality also reflects the isomorphism relation.
-/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open Analysis.SectionTen Analysis.SectionTen.HarishChandra ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V G X Y U : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup U] [Module ℂ U]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable {M : HC s X} {N : HC s Y} {T : HC s U}

theorem Respects.inverse {e : X ≃ₗ[ℂ] Y} (h : M.Respects N e.toLinearMap) :
    N.Respects M e.symm.toLinearMap := by
  constructor
  · intro g y
    apply e.injective
    change e (e.symm _) = e (M.K g (e.symm y))
    rw [LinearEquiv.apply_symm_apply]
    exact ((h.compact g (e.symm y)).trans
      (congrArg (N.K g) (e.apply_symm_apply y))).symm
  intro a y
  apply e.injective
  change e (e.symm _) = e (M.D a (e.symm y))
  rw [LinearEquiv.apply_symm_apply]
  exact ((h.lie a (e.symm y)).trans (congrArg (N.D a) (e.apply_symm_apply y))).symm

theorem Isomorphic.refl (M : HC s X) : M.Isomorphic M :=
  ⟨LinearEquiv.refl ℂ X,respects_id M⟩

theorem Isomorphic.symm (h : M.Isomorphic N) : N.Isomorphic M := by
  obtain ⟨e,he⟩ := h
  exact ⟨e.symm,he.inverse⟩

theorem Isomorphic.trans (h : M.Isomorphic N) (k : N.Isomorphic T) :
    M.Isomorphic T := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := k
  exact ⟨e.trans f,hf.comp he⟩

def Respects.pull {f : X →ₗ[ℂ] Y} (h : M.Respects N f) :
    N.restricted →ₗ[ℂ] M.restricted :=
  (f.dualMap.comp N.restricted.subtype).codRestrict _
    (fun l ↦ M.pull_restricted N f h.compact l.prop)

variable [FiniteDimensional ℂ V] (hs : ClassicalCover s)

theorem Respects.pull_laws {f : X →ₗ[ℂ] Y} (h : M.Respects N f) :
    (N.restrictedDual hs).Respects (M.restrictedDual hs) h.pull := by
  constructor
  · intro g l
    apply Subtype.ext
    exact LinearMap.ext fun x ↦ congrArg l.val (h.compact g⁻¹ x).symm
  intro a l
  apply Subtype.ext
  exact LinearMap.ext fun x ↦ congrArg (fun y ↦ -l.val y) (h.lie a x).symm

theorem Isomorphic.dual (h : M.Isomorphic N) :
    (N.restrictedDual hs).Isomorphic (M.restrictedDual hs) := by
  obtain ⟨e,he⟩ := h
  let i : N.restricted ≃ₗ[ℂ] M.restricted := {
    he.pull with
    invFun := he.inverse.pull
    left_inv := fun l ↦ Subtype.ext (LinearMap.ext fun y ↦
      congrArg l.val (e.apply_symm_apply y))
    right_inv := fun l ↦ Subtype.ext (LinearMap.ext fun x ↦
      congrArg l.val (e.symm_apply_apply x)) }
  exact ⟨i,he.pull_laws hs⟩

theorem isomorphic_bidual (hm : M.FiniteLength) :
    M.Isomorphic ((M.restrictedDual hs).restrictedDual hs) :=
  ⟨M.bidualEquiv hs (M.finiteTypes_of_length hs hm),M.bidualEquiv_laws hs _⟩

theorem isomorphic_dual_iff (hm : M.FiniteLength) (hn : N.FiniteLength) :
    (M.restrictedDual hs).Isomorphic (N.restrictedDual hs) ↔ M.Isomorphic N := by
  refine ⟨fun h ↦ ?_,fun h ↦ h.symm.dual hs⟩
  exact (isomorphic_bidual hs hm).trans
    ((h.symm.dual hs).trans (isomorphic_bidual hs hn).symm)

end BMSZ.AC.HC
