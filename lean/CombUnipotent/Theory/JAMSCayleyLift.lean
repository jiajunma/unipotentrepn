import CombUnipotent.Theory.JAMSCayleyImage
import CombUnipotent.Theory.JAMSSignatureCoordinates
import CombUnipotent.Theory.JAMSSignatureCoordinatesProofs
import CombUnipotent.Theory.JAMSSignatureCoordinatesIdentities
import CombUnipotent.Theory.JAMSUnitaryForms

/-! # The phase-one lift into the actual signature group -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo

open Matrix UnitaryFock UnitaryFock.Covariant

/-- Put the positive coordinate first. -/
def splitCoordinates (cv : Bool) : Signature.Sq (cv, 1, 1) ≃ₐ[ℂ] Mat 2 :=
  Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv

theorem split_metric (cv : Bool) :
    splitCoordinates cv (Opposition.metric (cv, 1, 1)) = splitMetric :=
  one_one_metric

theorem split_determinant (cv : Bool) (A : Signature.Sq (cv, 1, 1)) :
    (splitCoordinates cv A).det = A.det :=
  Matrix.det_reindex_self finSumFinEquiv A

theorem split_isometry (cv : Bool) (A : Signature.Sq (cv, 1, 1)) :
    Signature.Unitary (cv, 1, 1) A ↔
      (splitCoordinates cv A)ᴴ * splitMetric * splitCoordinates cv A = splitMetric := by
  have h := reindex_pairing (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2) A
    (Opposition.metric (cv, 1, 1))
  change splitCoordinates cv (Aᴴ * Opposition.metric (cv, 1, 1) * A) =
    (splitCoordinates cv A)ᴴ * splitCoordinates cv (Opposition.metric (cv, 1, 1)) *
      splitCoordinates cv A at h
  rw [← split_metric cv, ← h, (splitCoordinates cv).injective.eq_iff]
  exact ⟨Family.metric_of_unitary, Family.unitary_of_metric⟩

theorem cayley_one : cayley 1 = 1 := by
  have h : realMatrix (1 : RealGL 2) = 1 := by
    ext i j
    by_cases h : i = j <;> simp [realMatrix, Matrix.one_apply, h]
  rw [cayley, h, mul_one]
  exact cayley_right_inverse

/-- The complex matrix homomorphism in the two original summands. -/
def cayleyHom (cv : Bool) : ↥generated →* Signature.Sq (cv, 1, 1) where
  toFun x := (splitCoordinates cv).symm (cayley x.val)
  map_one' := by rw [Subgroup.coe_one, cayley_one, map_one]
  map_mul' x y := by rw [Subgroup.coe_mul, cayley_mul, map_mul]

theorem cayley_coordinates (cv : Bool) (x : ↥generated) :
    splitCoordinates cv (cayleyHom cv x) = cayley x.val :=
  (splitCoordinates cv).apply_symm_apply _

theorem cayley_hom_continuous (cv : Bool) : Continuous (cayleyHom cv) :=
  (reindex_continuous (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm).comp
    (cayley_continuous.comp continuous_subtype_val)

theorem cayley_hom_det (cv : Bool) (x : ↥generated) :
    (cayleyHom cv x).det = 1 := by
  rw [← split_determinant cv, cayley_coordinates, cayley_determinant,
    generated_determinant x.property, Complex.ofReal_one]

/-- In both groups the phase-one representatives are multiplicative. -/
def cayleyLift (cv : Bool) : ↥generated →* Unitary cv (1, 1) where
  toFun x := ⟨((cayleyHom cv).toHomUnits x, 1), by
    constructor
    · change Signature.Unitary (cv, 1, 1) (cayleyHom cv x)
      rw [split_isometry, cayley_coordinates]
      exact cayley_metric _ (generated_determinant x.property)
    · change Signature.Phase (cv, 1, 1) (cayleyHom cv x) 1
      simp [Signature.Phase, cayley_hom_det]⟩
  map_one' := by
    apply Subtype.ext
    change ((cayleyHom cv).toHomUnits 1, (1 : ℂˣ)) = (1, 1)
    rw [map_one]
  map_mul' x y := by
    apply Subtype.ext
    change ((cayleyHom cv).toHomUnits (x * y), (1 : ℂˣ)) =
      ((cayleyHom cv).toHomUnits x * (cayleyHom cv).toHomUnits y, 1 * 1)
    rw [map_mul, one_mul]

theorem cayley_lift_continuous (cv : Bool) : Continuous (cayleyLift cv) := by
  apply Continuous.subtype_mk
  exact (lift_matrix_units (cayleyHom cv) (cayley_hom_continuous cv)).prodMk
    continuous_const

theorem lift_matrix (cv : Bool) (x : ↥generated) :
    unitaryMatrix (cayleyLift cv x) = cayley x.val :=
  cayley_coordinates cv x

theorem lift_scalar (cv : Bool) (x : ↥generated) :
    Signature.scalar _ (cayleyLift cv x) = 1 := rfl

theorem lift_surjective {cv : Bool} (y : Unitary cv (1, 1))
    (hd : (Signature.projection _ y).det = 1) (hz : Signature.scalar _ y = 1) :
    ∃ x : ↥generated, cayleyLift cv x = y := by
  have hu := (split_isometry cv _).mp (Signature.form_preserved y)
  obtain ⟨x, hx⟩ := cayley_surjective ((split_determinant cv _).trans hd) hu
  refine ⟨x, Signature.group_ext ((splitCoordinates cv).injective ?_) ?_⟩
  · exact (cayley_coordinates cv x).trans hx
  · exact (lift_scalar cv x).trans hz.symm

end BMSZ.Theory.Paper.JAMS.RankTwo
