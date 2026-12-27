import CombUnipotent.Theory.FineExteriorProjection
import CombUnipotent.Theory.GeneralLinearUnitaryCover

/-! # The genuine determinant character on the compact real Levi -/

noncomputable section

namespace BMSZ.Theory.FineExterior
open scoped Classical

open BMSZ.Orbit
open GoodUnitary (Slots)
open GLUnitary (standard block signDet Piece realCharacter)
open Matrix TypeA
variable {b : DualPart} {hb : b.SortedGE} {I : Type} [LinearOrder I] [Fintype I]

variable {H K : Type} [Group H] [Group K] {e : I ≃ Slots b} {r : H →* K}
    {ρ : K →* Matrix I I ℂ} {χ : K →* ℂ}

open GLUnitary (cover chi deck projection)

/-- Determinant in the standard compact coordinates. -/
theorem Orth.full_sign {q : standard b ℝ} (hq : Orth q) (e : I ≃ Slots b) :
    (projected e q).det = signDet _ q.val := by
  let M := q.val.val
  have he : M.det * M.det = 1 := by
    calc
      _ = M.det * M.transpose.det := by rw [det_transpose]
      _ = 1 := by rw [← det_mul,show M * M.transpose = 1 from
        (congrArg (M * ·) hq).trans q.val.val_inv,det_one]
  have hd : (projected e q).det = (M.det : ℂ) := by
    change ((Complex.ofRealHom.mapMatrix M).submatrix e e).det = Complex.ofRealHom M.det
    rw [RingHom.map_det,det_submatrix_equiv_self]
  rw [hd]
  change (M.det : ℂ) = if 0 < M.det then (1 : ℂ) else -1
  rcases sq_eq_one_iff.mp (show M.det ^ 2 = 1 by rwa [pow_two]) with h|h <;> norm_num [h]

/-- Both possible compact half-determinant conventions give the
genuine character of the Cartesian square in Construction (2.6). -/
def Half (ρ : K →* Matrix I I ℂ) (χ : K →* ℂ) : Prop :=
  ∀ k, (χ k)^2 = (ρ k).det

namespace Projection
variable (Q : Projection e r ρ) (hχ : Half ρ χ)

include hχ in
theorem square (h : H) : (χ (r h))^2 = signDet _ (Q.q h).val := by
  rw [hχ,Q.matrix,(Q.orth h).full_sign]

/-- Map to the actual two-fold cover of GL from the projection and the
chosen square root. The square condition is checked in Lean. -/
def lift : H →* cover (Slots b) where
  toFun h := ⟨((Q.q h).val,χ.toHomUnits (r h)),(GLUnitary.mem_cover _).mpr (Q.square hχ h)⟩
  map_one' := by
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val (map_one Q.q)
    · exact (congrArg χ.toHomUnits (map_one r)).trans (map_one χ.toHomUnits)
  map_mul' h x := by
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val (map_mul Q.q h x)
    · exact (congrArg χ.toHomUnits (map_mul r h x)).trans (map_mul χ.toHomUnits _ _)

theorem project_lift (h : H) :
    projection _ (Q.lift hχ h) = (Q.q h).val := rfl

theorem chi_lift (h : H) : chi _ (Q.lift hχ h) = χ (r h) := rfl

theorem deck_lift (z : H) (hz : Q.q z = 1) (hc : χ (r z) = -1) :
    Q.lift hχ z = deck _ :=
  Subtype.ext (Prod.ext (congrArg Subtype.val hz) (Units.ext hc))

/-- The two sheets both occur over every orthogonal point once the
compact deck element is present. -/
theorem onto_cover (z : H) (hz : Q.q z = 1) (hc : χ (r z) = -1)
    (x : cover (Slots b)) (q : standard b ℝ) (hq : Orth q) (he : projection _ x = q.val) :
    ∃ h, Q.lift hχ h = x := by
  obtain ⟨h,rfl⟩ := Q.onto q hq
  rcases (GLUnitary.fiber x (Q.lift hχ h)).mp he with hh|hh
  · exact ⟨h,hh.symm⟩
  · exact ⟨z*h,by rw [map_mul,Q.deck_lift hχ z hz hc,← hh]⟩

end Projection

end BMSZ.Theory.FineExterior
