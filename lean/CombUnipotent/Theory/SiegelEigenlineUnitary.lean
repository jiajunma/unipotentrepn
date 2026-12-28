import CombUnipotent.Theory.SiegelOrthogonalRows

/-! # A nonfixed eigenline of a nonidentity unitary matrix -/

noncomputable section

namespace BMSZ.Theory.SiegelEigenline
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet Matrix
open SiegelInfinitesimal SiegelPropagation

variable {m : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {X Y P : Mat m} {v w : Fin m → ℂ} {z : ℂ}

open scoped ComplexOrder

theorem norm_ne (hv : v ≠ 0) : star v ⬝ᵥ v ≠ 0 :=
  fun h ↦ hv (dotProduct_star_self_eq_zero.mp h)

theorem unitary (h : Yᴴ * Y = 1) (v w : Fin m → ℂ) :
    star (Y *ᵥ v) ⬝ᵥ Y *ᵥ w = star v ⬝ᵥ w := by
  rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,h,one_mulVec]

theorem fixed (h : Yᴴ * Y = 1) (hv : Y *ᵥ v = v) (w : Fin m → ℂ) :
    star v ⬝ᵥ Y *ᵥ w = star v ⬝ᵥ w := by
  simpa only [hv] using unitary h v w

theorem orthogonal (h : Yᴴ * Y = 1) (hv : Y *ᵥ v = v)
    (hw : Y *ᵥ w = z • w) (hz : z ≠ 1) : star v ⬝ᵥ w = 0 := by
  have he := fixed h hv w
  rw [hw,dotProduct_smul,smul_eq_mul] at he
  exact (mul_eq_zero.mp (show (z-1) * (star v ⬝ᵥ w) = 0 by
    rw [sub_mul,one_mul,he,sub_self])).resolve_left (sub_ne_zero.mpr hz)

theorem norm_mul (h : Yᴴ * Y = 1) (hv : v ≠ 0) (he : Y *ᵥ v = z • v) :
    star z * z = 1 := by
  have hh := unitary h v v
  rw [he,star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc] at hh
  exact mul_right_cancel₀ (norm_ne hv) (hh.trans (one_mul _).symm)

theorem line (h : Yᴴ * Y = 1) (ne : Y ≠ 1) :
    ∃ (v : Fin m → ℂ) (z : ℂ), v ≠ 0 ∧ z ≠ 1 ∧ Y *ᵥ v = z • v := by
  let T : End ℂ (Fin m → ℂ) := Y.mulVecLin
  let W := LinearMap.range (T - LinearMap.id)
  have hw : W ≠ ⊥ := by
    intro he
    have hz : T = LinearMap.id := sub_eq_zero.mp (LinearMap.range_eq_bot.mp he)
    apply ne
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [one_mulVec]
    exact DFunLike.congr_fun hz _
  have hs (v) (hv : v ∈ W) : T v ∈ W := by
    obtain ⟨w,rfl⟩ := hv
    exact ⟨T w,(map_sub T (T w) w).symm⟩
  let _ : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hw
  obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue (T.restrict hs)
  obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
  have hf : v.val ≠ 0 := fun h₀ ↦ hv.2 (Subtype.ext h₀)
  have he : Y *ᵥ v.val = z • v.val := congrArg Subtype.val hv.apply_eq_smul
  refine ⟨v.val,z,hf,?_,he⟩
  intro he'
  rw [he',one_smul] at he
  obtain ⟨w,hw⟩ := v.prop
  apply norm_ne hf
  have hu := fixed h he w
  change Y *ᵥ w - w = v.val at hw
  exact hw ▸ (show star (Y *ᵥ w - w) ⬝ᵥ (Y *ᵥ w - w) = 0 by
    rw [dotProduct_sub,hw,hu,sub_self])

end BMSZ.Theory.SiegelEigenline
