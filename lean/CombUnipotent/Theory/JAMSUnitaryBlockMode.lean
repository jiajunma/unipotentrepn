import CombUnipotent.Theory.JAMSSignedBlock
import CombUnipotent.Theory.JAMSMatchedMode
import CombUnipotent.Theory.JAMSBoundaryScalar

/-! # A compact block weight on the original unitary representation -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Family Analysis InducedUnitary Orbit Minimal RankTwo PolarPath
open UnitaryFock UnitaryFock.Covariant UnitaryFock.Covariant.Signature
open scoped Real

variable {cv : Bool} {z : Signs} {X : Action (Unitary cv z)}
  {d : Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V}

theorem first_commutes [SeparatingDual ℂ X.V] (hd : Differentiates unitaryMatrix X d)
    (k : compactPart (cv, z)) (x : X.V) :
    X.act (includeCompact (cv, z) k) (firstTrace X d x) =
      firstTrace X d (X.act (includeCompact (cv, z) k) x) := by
  obtain ⟨c, _, _, hm, hw⟩ := first_circle hd
  let g := includeCompact (cv, z) k
  have he : ∀ t, g * c t * g⁻¹ = c t := by
    intro t
    rw [show g * c t = c t * g from hm k t, mul_inv_cancel_right]
  have ha := conjugate_flow X c g hw
    (Z := (2 * Complex.I : ℂ) • firstTrace X d) (by simp_rw [he]; exact hw) x
  rw [LinearMap.smul_apply, map_smul, LinearMap.smul_apply] at ha
  exact (smul_right_injective X.V (by simp : (2 * Complex.I : ℂ) ≠ 0)) ha

theorem half_block_weight (n : ℤ) (x y : ℂ)
    (h : (2 * Complex.I : ℂ) * x = (n * Complex.I : ℂ) * y) :
    x = (n : ℂ) / 2 * y := by
  apply mul_left_cancel₀ (by simp : (2 * Complex.I : ℂ) ≠ 0)
  rw [h]
  ring

/-- No simplicity or special annihilator is used to obtain the first
weight. The period includes the phase of the determinant cover. -/
theorem unitary_block_mode [PolynormableSpace ℂ X.V] [FirstCountableTopology X.V]
    (hn : Nontrivial X.V)
    (hc : @CompleteSpace X.V (IsTopologicalAddGroup.rightUniformSpace _))
    (ho : ∀ v, Continuous fun g ↦ X.act g v)
    (hd : Differentiates unitaryMatrix X d) :
    (∀ (k : compactPart (cv, z)) x, X.act (includeCompact (cv, z) k) (firstTrace X d x) =
      firstTrace X d (X.act (includeCompact (cv, z) k) x)) ∧
    ∃ (n : ℤ) (l : X.V →L[ℂ] ℂ), (∃ v, l v ≠ 0) ∧
      ∀ x, l (firstTrace X d x) = (n : ℂ) / 2 * l x := by
  have : SeparatingDual ℂ X.V := SectionTen.Moment.separating
  obtain ⟨c, h, hp, _, hf⟩ := first_circle hd
  obtain ⟨n, v, l, hv, _, hl⟩ := matched_mode X hn hc ho c h.cont h.zero h.add hp
  refine ⟨first_commutes hd, n, l, ⟨v, hv⟩, fun x ↦ ?_⟩
  have h₁ := hf.2.2 x l
  change HasDerivAt (fun t ↦ l (X.act (c t) x))
    (l (((2 * Complex.I : ℂ) • firstTrace X d) x)) 0 at h₁
  simp_rw [hl] at h₁
  have he := h₁.unique (character_derivative_zero _ _)
  rw [LinearMap.smul_apply, map_smul, smul_eq_mul] at he
  exact half_block_weight _ _ _ he

end BMSZ.Theory.Paper.JAMS
