import CombUnipotent.Theory.FineMatrixCoordinates
import CombUnipotent.Analysis.PositiveClassification

/-! # Transport through the classical classification of the project -/

noncomputable section

namespace BMSZ.Theory.FineMatrix
open BMSZ.Orbit
open GLUnitary (standard)
open GoodUnitary (Slots)
open ClassicalSpace (Coord)
open Matrix
open scoped Classical ComplexConjugate

namespace Frame

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {C : ClassicalSpace V} {E : ClassicalSpace W} {n : ℕ}
    (e : V ≃ₗ[ℂ] W) (hJ : ∀ x, e (C.J x) = E.J (e x)) (hL : ∀ x, e (C.L x) = E.L (e x))
    (hB : ∀ x y, E.B (e x) (e y) = C.B x y)

/-- Transport a compact isometry through an identification respecting
the form, the real structure and the Cartan operator. -/
def move (u : C.compactGroup) : E.compactGroup := by
  refine ⟨e.symm.trans (u.val.trans e),⟨?_,?_⟩,?_⟩
  · intro x y
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,hB]
    exact u.property.1.1 x y
  · intro x
    obtain ⟨x,rfl⟩ := e.surjective x
    simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,← hJ]
    exact congrArg e (u.property.1.2 x)
  · intro x
    obtain ⟨x,rfl⟩ := e.surjective x
    simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,← hL]
    exact congrArg e (u.property.2 x)

theorem move_det (u : C.compactGroup) :
    LinearMap.det (move e hJ hL hB u).val.toLinearMap = LinearMap.det u.val.toLinearMap :=
  LinearMap.det_conj u.val.toLinearMap e

/-- The same coordinates give a frame on any isometric classical space. -/
def transport (F : Frame C n) : Frame E n where
  inl := e.toLinearMap.comp F.inl
  read := F.read.comp e.symm.toLinearMap
  section_ x := by
    change F.read (e.symm (e (F.inl x))) = x
    rw [e.symm_apply_apply,F.section_]
  isotropic x y := (hB _ _).trans (F.isotropic x y)
  real x := (hJ _).symm.trans (congrArg e (F.real x))
  metric := by
    obtain ⟨c,hc,h⟩ := F.metric
    refine ⟨c,hc,fun x y ↦ ?_⟩
    change E.B (E.L (e (F.inl x))) (E.J (e (F.inl y))) = _
    rw [← hL,← hJ,hB]
    exact h x y
  stable u x hx := by
    have hJ' (x : W) : e.symm (E.J x) = C.J (e.symm x) := by
      apply e.injective
      rw [e.apply_symm_apply,hJ,e.apply_symm_apply]
    have hL' (x : W) : e.symm (E.L x) = C.L (e.symm x) := by
      apply e.injective
      rw [e.apply_symm_apply,hL,e.apply_symm_apply]
    have hB' (x y : W) : C.B (e.symm x) (e.symm y) = E.B x y := by
      rw [← hB,e.apply_symm_apply,e.apply_symm_apply]
    have he := F.stable (move e.symm hJ' hL' hB' u) (e.symm x) hx
    change F.read (e.symm (u.val (e (e.symm x)))) = 0 at he
    rw [e.apply_symm_apply] at he
    exact he
  lift M hM := by
    obtain ⟨u,hu,he⟩ := F.lift M hM
    refine ⟨move e hJ hL hB u,(move_det e hJ hL hB u).trans hu,fun x ↦ ?_⟩
    change e (u.val (e.symm (e (F.inl x)))) = e (F.inl _)
    rw [e.symm_apply_apply,he]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- Classification supplies the isometry. There is no extra assumption
of a compatible choice of Witt coordinates. -/
def classified (F : Frame C n) (hs : C.gradingSignature = E.gradingSignature)
    (hε : C.ε = E.ε) (hd : C.d = E.d) : Frame E n :=
  let h := Analysis.Symplectic.Classification.classify C E hs hε hd
  transport h.choose h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2 F

end Frame

end BMSZ.Theory.FineMatrix
