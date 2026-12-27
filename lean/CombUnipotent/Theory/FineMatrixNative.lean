import CombUnipotent.Theory.FineMatrixTransport
import CombUnipotent.Analysis.IntegralTenStage

/-! # Actual matrix covers and their determinant-one subgroups -/

noncomputable section

namespace BMSZ.Theory.FineMatrix
open BMSZ.Orbit
open GLUnitary (standard)
open GoodUnitary (Slots)
open ClassicalSpace (Coord)
open Matrix
open scoped Classical ComplexConjugate

open Analysis.SectionTen.InductionStep
namespace Native
variable (S : ClassicalGroup)

/-- Use the same defining action and compact covering kernel as the
analytic induction, without demanding faithfulness. -/
def full : Model S.space S.G where
  act := S.matrix.rep.toMonoidHom.comp S.native.cover.proj
  covers u _ := by
    obtain ⟨g,hg⟩ := S.native.cover.onto (S.matrix.rep.symm u)
    exact ⟨g,by change S.matrix.rep (S.native.cover.proj g) = u; rw [hg,MulEquiv.apply_symm_apply]⟩

theorem full_compact : (full S).compact = S.native.K := rfl

theorem full_coefficients : (full S).Coefficients := by
  intro x f
  let b := S.space.polarBasis
  have hm : Continuous S.matrix.matrix := S.native.native.continuous
  have hc := (hm.comp S.native.cover.cont).matrix_mulVec
    (continuous_const (y := (b.repr x : Fin (Module.finrank ℂ S.V) → ℂ)))
  have hf := (f.comp b.equivFun.symm.toLinearMap).continuous_of_finiteDimensional.comp hc
  refine hf.congr ?_
  intro g
  change f (b.equivFun.symm (LinearMap.toMatrix b b
    ((full S).act g).val.toLinearMap *ᵥ (b.repr x : Fin (Module.finrank ℂ S.V) → ℂ))) = _
  rw [LinearMap.toMatrix_mulVec_repr,← b.equivFun_apply,LinearEquiv.symm_apply_apply]
  rfl

/-- Restrict to determinant one in the defining action, as required
for the special orthogonal groups in Counting. -/
def special : Subgroup S.G where
  carrier := {g | LinearMap.det ((full S).act g).val.toLinearMap = 1}
  one_mem' := by
    change LinearMap.det ((full S).act 1).val.toLinearMap = 1
    rw [map_one]
    exact LinearMap.det_id
  mul_mem' := by
    intro x y hx hy
    change LinearMap.det ((full S).act (x*y)).val.toLinearMap = 1
    rw [map_mul]
    exact (map_mul LinearMap.det ((full S).act x).val.toLinearMap
      ((full S).act y).val.toLinearMap).trans ((congrArg₂ (· * ·) hx hy).trans (one_mul _))
  inv_mem' := by
    intro x hx
    have he := map_mul LinearMap.det ((full S).act x).val.toLinearMap
      ((full S).act x⁻¹).val.toLinearMap
    change LinearMap.det ((full S).act x).val.toLinearMap = 1 at hx
    rw [hx,one_mul] at he
    refine he.symm.trans ?_
    change LinearMap.det ((full S).act x * (full S).act x⁻¹).val.toLinearMap = 1
    rw [← map_mul,mul_inv_cancel,map_one]
    exact LinearMap.det_id

theorem special_closed : IsClosed (special S : Set S.G) := by
  have hm : Continuous S.matrix.matrix := S.native.native.continuous
  apply isClosed_eq _ continuous_const
  refine (hm.comp S.native.cover.cont).matrix_det.congr ?_
  intro g
  exact LinearMap.det_toMatrix S.space.polarBasis ((full S).act g).val.toLinearMap

/-- The matrix-cover model on the actual closed subgroup. -/
def restricted : Model S.space (special S) where
  act := (full S).act.comp (special S).subtype
  covers u hu := by
    obtain ⟨g,hg⟩ := (full S).covers u hu
    have he : g ∈ special S := by
      change LinearMap.det ((full S).act g).val.toLinearMap = 1
      rw [hg,hu]
    exact ⟨⟨g,he⟩,hg⟩

theorem restricted_coefficients : (restricted S).Coefficients :=
  fun x f ↦ (full_coefficients S x f).comp continuous_subtypeVal

theorem restricted_compact : CompactSpace (restricted S).compact :=
  isCompact_iff_compactSpace.mp ((special_closed S).isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_iff_compactSpace.mpr S.native.compact))

open Analysis.Polar.Lie ClassicalSpace

/-- The signed orthogonal frame for the B and D target groups in
Counting (6.19). The label of the original group may also be C. -/
def orthogonal {n r : ℕ} (h : S.sig.kind = .B ∨ S.sig.kind = .D)
    (hp : S.sig.p = n) (hq : S.sig.q = n+r) : Frame S.space n :=
  (Frame.orthogonalFrame n r).classified
    (by rw [orthogonal_signature,S.native.matched.signature,hp,hq])
    (by rw [S.native.matched.eps]; rcases h with h|h <;> simp [sign,Analysis.Polar.Lie.diagonal,h]; all_goals rfl)
    (by rw [S.native.matched.d]; rcases h with h|h <;> simp [grading,h]; all_goals rfl)

/-- The split symplectic frame, in particular for the metaplectic cover. -/
def symplectic {n : ℕ} (h : S.sig.kind = .M ∨ S.sig.kind = .C)
    (hp : S.sig.p = n) (hq : S.sig.q = n) : Frame S.space n :=
  (Frame.symplecticFrame n).classified
    (by rw [symplectic_signature,S.native.matched.signature,hp,hq])
    (by rw [S.native.matched.eps]; rcases h with h|h <;> simp [sign,Analysis.Polar.Lie.diagonal,h]; all_goals rfl)
    (by rw [S.native.matched.d]; rcases h with h|h <;> simp [grading,h]; all_goals rfl)

end Native

end BMSZ.Theory.FineMatrix
