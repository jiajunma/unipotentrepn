import CombUnipotent.Annihilator.VermaLength

/-! # Adjoining one vector which is highest modulo a submodule -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D}
variable {X : Type} [AddCommGroup X] [Module ℂ X] [Module D.U X] [IsScalarTower ℂ D.U X]

theorem finite_comap_quotient {A : Type} [Ring A] {V : Type} [AddCommGroup V] [Module A V]
    (U : Submodule A V) (L : Submodule A (V ⧸ U))
    (hu : IsFiniteLength A U) (hl : IsFiniteLength A L) :
    IsFiniteLength A (L.comap U.mkQ) := by
  let S := L.comap U.mkQ
  have hle : U ≤ S := fun x hx ↦ by
    change U.mkQ x ∈ L
    rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero U).mpr hx]
    exact L.zero_mem
  let p := Submodule.inclusion hle
  let q := (U.mkQ.comp S.subtype).codRestrict L (fun x ↦ x.prop)
  have he : LinearMap.range p = LinearMap.ker q := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact Subtype.ext ((Submodule.Quotient.mk_eq_zero U).mpr x.prop)
    intro y hy
    have hz : U.mkQ y.val = 0 := congrArg Subtype.val (show q y = 0 from hy)
    exact ⟨⟨y.val,(Submodule.Quotient.mk_eq_zero U).mp hz⟩,rfl⟩
  obtain ⟨nu,au⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hu
  obtain ⟨nl,al⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hl
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_range_eq_ker p q he,isArtinian_of_range_eq_ker p q he⟩

namespace Flag.Roots
variable (R : B.Roots)

theorem extend_finite (ho : CentreOrbits R) (U : Submodule D.U X)
    (hu : IsFiniteLength D.U U) (μ : B.Weight) (x : X)
    (hk : R.relations μ ≤ PBW.relations (differentiated D.U (X ⧸ U)) (U.mkQ x)) :
    ∃ V : Submodule D.U X, U ≤ V ∧ x ∈ V ∧ IsFiniteLength D.U V := by
  let f : D.U →ₗ[D.U] (X ⧸ U) := {
    toFun r := r • U.mkQ x
    map_add' := fun r s ↦ add_smul r s _
    map_smul' := fun r s ↦ mul_smul r s _ }
  let q := (R.relations μ).liftQ f (fun a ha ↦ hk ha)
  have hl : IsFiniteLength D.U (LinearMap.range q) :=
    IsFiniteLength.of_surjective (R.verma_length μ ho) (LinearMap.range_eq_top.mp q.range_rangeRestrict)
  refine ⟨q.range.comap U.mkQ,?_,?_,finite_comap_quotient U _ hu hl⟩
  · intro y hy
    change U.mkQ y ∈ q.range
    rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero U).mpr hy]
    exact q.range.zero_mem
  exact ⟨(R.relations μ).mkQ 1,one_smul D.U (U.mkQ x)⟩

end Flag.Roots
end BMSZ.Counting.Continuation.AV
