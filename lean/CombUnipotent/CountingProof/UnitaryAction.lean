import CombUnipotent.CountingProof.UnitarySpace
import CombUnipotent.CountingProof.UnitaryRange
import CombUnipotent.CountingProof.StandardAction

/-! # Comparing the matrix cover with the ordinary action of (6.23)

The underlying linear action of a determinant sheet is the ordinary
stabilizer action. Its coordinate change respects determinants and
identifies the lifted block action with the previously constructed
faithful action on the two underlying groups.
-/

noncomputable section

namespace BMSZ.Counting.Standard.UnitaryBlocks
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix

variable {b g : GroupLabel}
variable {cv : Bool}

def automorphism (g : GroupLabel) : (Sq g)ˣ ≃* V g ≃ₗ[ℂ] V g :=
  Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (V g))

theorem automorphism_apply (A : (Sq g)ˣ) (v : V g) :
    automorphism g A v = A.val *ᵥ v := rfl

theorem automorphism_det (A : (Sq g)ˣ) :
    (LinearEquiv.det (automorphism g A) : ℂ) = A.val.det := by
  rw [LinearEquiv.coe_det]
  change LinearMap.det (Matrix.mulVecLin A.val) = _
  rw [Matrix.det_mulVecLin]

def action (g : GroupLabel) : group g →* (signatureSpace g).group where
  toFun x := ⟨automorphism g x.val.1, form_preserved x⟩
  map_one' := Subtype.ext ((automorphism g).map_one)
  map_mul' x y := Subtype.ext ((automorphism g).map_mul x.val.1 y.val.1)

theorem action_apply (x : group g) (v : V g) : (action g x).val v = projection g x *ᵥ v := rfl

theorem action_onto (g : GroupLabel) : Function.Surjective (action g) := by
  rintro ⟨e, he⟩
  obtain ⟨A, rfl⟩ := (automorphism g).surjective e
  obtain ⟨x, hx⟩ := lift_matrix (A := A.val) (g := g) he
  exact ⟨x, Subtype.ext (congrArg (automorphism g) (Units.ext hx))⟩

theorem action_plain (h : g.1 = false) : Function.Bijective (action g) := by
  refine ⟨?_, action_onto g⟩
  intro x y he
  have hm : x.val.1 = y.val.1 := (automorphism g).injective (congrArg Subtype.val he)
  exact plain_injective h (congrArg Units.val hm)

theorem action_phase (h : g.1 = true) (x : group g) :
    scalar g x ^ 2 = (LinearEquiv.det (action g x).val : ℂ) := by
  have hz := phase_eq x
  rw [Phase, ite_eq_left h] at hz
  exact hz.trans (automorphism_det x.val.1).symm

theorem action_merge (h : cv = true → b.1 = true ∧ g.1 = true) (x : group b × group g) :
    action _ (merge cv h x) =
      blockHom _ (UnitaryData.blocks (split_preserves cv b g).symm)
        (action b x.1, action g x.2) := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  let e := split cv b g
  have he : (action _ (merge cv h x)).val v =
      e.symm ((action b x.1).val (left v), (action g x.2).val (right v)) := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, action_apply, merge_matrix]
    exact Prod.ext (diagonal_left _ _ v) (diagonal_right _ _ v)
  refine he.trans ?_
  have hv : e.symm (left v, right v) = v := e.symm_apply_apply v
  exact (blockHom_apply (UnitaryData.blocks (split_preserves cv b g).symm)
    (action b x.1) (action g x.2) (left v) (right v)).symm.trans (congrArg _ hv)

end BMSZ.Counting.Standard.UnitaryBlocks
