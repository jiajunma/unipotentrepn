import CombUnipotent.Theory.SiegelEigenlineNull

/-! # Picking a nonfixed isotropic eigenline in the compact defining group -/

noncomputable section

namespace BMSZ.Theory.SiegelEigenline
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet Matrix
open SiegelInfinitesimal SiegelPropagation

variable {m : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {X Y P : Mat m} {v w : Fin m → ℂ} {z : ℂ}

theorem negative (h : SiegelWitt.Isometry Q Y) (he : Y *ᵥ v = z • v)
    (hz : z ≠ 1) (hn : ¬null Q v) : z = -1 := by
  have hb : Y *ᵥ v ⬝ᵥ Q.J *ᵥ (Y *ᵥ v) = v ⬝ᵥ Q.J *ᵥ v := by
    rw [SiegelBlock.bilinear,mulVec_mulVec v (Q.sharp Y) Y,h.compatible,h.unitary,one_mulVec]
  rw [he,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc] at hb
  have hs : z^2 = 1 := by
    rw [sq]
    exact mul_right_cancel₀ (show v ⬝ᵥ Q.J *ᵥ v ≠ 0 from hn) (hb.trans (one_mul _).symm)
  exact (sq_eq_one_iff.mp hs).resolve_left hz

theorem choose (Y : H Q) (ne : Y ≠ 1) :
    ∃ (v : Fin m → ℂ) (z : ℂ), v ≠ 0 ∧ z ≠ 1 ∧ Y.val *ᵥ v = z • v ∧ null Q v := by
  obtain ⟨v,z,hv,hz,he⟩ := line Y.prop.1.unitary (fun h ↦ ne (Subtype.ext h))
  by_cases hn : null Q v
  · exact ⟨v,z,hv,hz,he,hn⟩
  have hb : b = false := by
    cases b
    · rfl
    exact (hn (alternating Q v)).elim
  rw [negative Y.prop.1 he hz hn,neg_smul,one_smul] at he
  obtain ⟨w,u,hw,hu,hy,ho⟩ := second Y.prop.1.unitary (Y.prop.2 hb) hv he
  by_cases hn' : null Q w
  · exact ⟨w,u,hw,hu,hy,hn'⟩
  rw [negative Y.prop.1 hy hu hn',neg_smul,one_smul] at hy
  obtain ⟨t,ht⟩ := null_vector Q v w hn'
  refine ⟨_, -1,nonzero hv ho t,by norm_num,?_,ht⟩
  rw [mulVec_add,mulVec_smul,he,hy,neg_smul,one_smul,smul_neg,neg_add]

end BMSZ.Theory.SiegelEigenline
