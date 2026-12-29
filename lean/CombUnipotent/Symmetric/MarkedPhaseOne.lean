import CombUnipotent.Symmetric.MarkedSheetTopology

/-! # Lifting special unitary actions with constant phase on either signature sheet -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Standard Standard.UnitaryBlocks BMSZ.UnitaryFock Covariant Covariant.Signature

variable {E : Type*} [Group E] {g : GroupLabel}

theorem phaseOne_mem (f : V g ≃ₗ[ℂ] V g) (hu : f ∈ (signatureSpace g).group)
    (hd : LinearMap.det f.toLinearMap = 1) :
    ((automorphism g).symm f, 1) ∈ group g := by
  let A := (automorphism g).symm f
  have he : automorphism g A = f := (automorphism g).apply_symm_apply _
  have ha : automorphism g A ∈ (signatureSpace g).group := he.symm ▸ hu
  have hm : A.val.det = 1 := by
    rw [← automorphism_det, he, LinearEquiv.coe_det, hd]
  change Signature.Unitary g A.val ∧ Phase g A.val 1
  exact ⟨ha, by simp [Phase, hm]⟩

variable (f : E →* V g ≃ₗ[ℂ] V g)
  (hu : ∀ p, f p ∈ (signatureSpace g).group)
  (hd : ∀ p, LinearMap.det (f p).toLinearMap = 1)

def phaseOne : E →* group g where
  toFun p := ⟨((automorphism g).symm (f p), 1), phaseOne_mem _ (hu p) (hd p)⟩
  map_one' := Subtype.ext (Prod.ext (by
    change (automorphism g).symm (f 1) = 1
    rw [map_one, map_one]) rfl)
  map_mul' p q := Subtype.ext (Prod.ext (by
    change (automorphism g).symm (f (p * q)) = (automorphism g).symm (f p) * (automorphism g).symm (f q)
    rw [map_mul, map_mul]) (one_mul _).symm)

theorem phaseOne_linear (p : E) : Sheet.linear g (phaseOne f hu hd p) = f p :=
  (automorphism g).apply_symm_apply _

theorem phaseOne_scalar (p : E) : scalar g (phaseOne f hu hd p) = 1 := rfl

theorem phaseOne_continuous [TopologicalSpace E] [ContinuousInv E]
    {n : ℕ} (B : Basis (Fin n) ℂ (V g))
    (hc : Continuous fun p ↦ Frame.coordinates B (f p)) : Continuous (phaseOne f hu hd) := by
  apply into_group
  · simp_rw [← Sheet.projection_coordinates, phaseOne_linear]
    exact Frame.continuous_change B (Pi.basisFun ℂ (Axis g)) hc
  · simp_rw [phaseOne_scalar]
    exact continuous_const

end BMSZ.Counting.Symmetric.Marked.Cartan
